module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# DF05 evaluator, ev-core: the fixed-point complex ball

`FBall` is a complex ball in integer fixed point: centre `(re + im * I) / S` for a scale `S : ℕ`
(a parameter; the evaluator uses the odd scale `scaleOf B = 2^B + 51`, never `2^k`), radius
`rad / S`. Everything is `Int`/`Nat` arithmetic, structural recursion, outward rounding, one
soundness lemma per operation. No `ℚ`, no `Array`, no well-founded recursion (lean-efficient §0, §2).

Kernel cost model for the operations (lean-efficient §2: about 40 to 70 µs per integer operation
in a structural pass): `add` 3 ops, `mul` about 14 ops (4 big products, 2 floor divisions, the
radius bound), so a 224-bit `mul` is of the order of 1 ms.
-/

namespace CatalanCore.Uniform.Decay.Machine.Eval

/-- A complex ball in fixed point at scale `S`: centre `(re + im I)/S`, radius `rad/S`. -/
structure FBall where
  re : Int
  im : Int
  rad : Nat

/-- The odd scale for `B` bits (the recorded fix for the low-64 trap: `2^128 + 51`). -/
def scaleOf (B : Nat) : Nat := 2 ^ B + 51

theorem scaleOf_pos (B : Nat) : 0 < scaleOf B := by unfold scaleOf; positivity

theorem scaleOf_odd {B : Nat} (hB : 1 ≤ B) : scaleOf B % 2 = 1 := by
  unfold scaleOf
  obtain ⟨k, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
  rw [pow_succ]; omega

/-- Ceiling division on `ℕ` (rounds a radius outward). -/
def ceilDiv (a S : Nat) : Nat := (a + (S - 1)) / S

theorem ceilDiv_ge (a : Nat) {S : Nat} (hS : 0 < S) : (a : ℝ) / S ≤ (ceilDiv a S : ℕ) := by
  have h1 : a ≤ S * ceilDiv a S := by
    unfold ceilDiv
    have e1 := Nat.div_add_mod (a + (S - 1)) S
    have e2 := Nat.mod_lt (a + (S - 1)) hS
    generalize (a + (S - 1)) / S = q at *
    generalize (a + (S - 1)) % S = r at *
    omega
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [div_le_iff₀ hS']
  have : (a : ℝ) ≤ ((S * ceilDiv a S : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at this
  linarith

/-- Floor division by a positive integer errs by less than one unit. -/
theorem floorDiv_err (x d : Int) (hd : 0 < d) :
    |(x : ℝ) / (d : ℝ) - ((x / d : Int) : ℝ)| < 1 := by
  have h1 := Int.mul_ediv_add_emod x d
  have h2 := Int.emod_nonneg x (ne_of_gt hd)
  have h3 := Int.emod_lt_of_pos x hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key : (x : ℝ) = (d : ℝ) * ((x / d : Int) : ℝ) + ((x % d : Int) : ℝ) := by
    exact_mod_cast h1.symm
  have h2' : (0 : ℝ) ≤ ((x % d : Int) : ℝ) := by exact_mod_cast h2
  have h3' : ((x % d : Int) : ℝ) < (d : ℝ) := by exact_mod_cast h3
  rw [abs_lt]
  constructor
  · have : ((x / d : Int) : ℝ) ≤ (x : ℝ) / d := by
      rw [le_div_iff₀ hd']; linarith
    linarith
  · have : (x : ℝ) / d < ((x / d : Int) : ℝ) + 1 := by
      rw [div_lt_iff₀ hd']; linarith
    linarith

theorem natAbs_cast (n : Int) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  have h : ((n.natAbs : ℕ) : ℤ) = |n| := Int.natCast_natAbs n
  have h2 : (((n.natAbs : ℕ) : ℤ) : ℝ) = ((|n| : ℤ) : ℝ) := by rw [h]
  rw [Int.cast_natCast, Int.cast_abs] at h2
  exact h2

/-- Two components each within `1` units of the scale give a complex error of at most `2/S`. -/
theorem norm_round_le {S : ℕ} (hS : 0 < S) (u v : ℝ) (p q : Int)
    (hp : |u - (p : ℝ)| ≤ 1) (hq : |v - (q : ℝ)| ≤ 1) :
    ‖(⟨u / S, v / S⟩ : ℂ) - ⟨(p : ℝ) / S, (q : ℝ) / S⟩‖ ≤ 2 / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hS']
  have h2 : |u - p| + |v - q| ≤ 2 := by linarith
  have : (|u - p| + |v - q|) / (S : ℝ) ≤ 2 / S := by gcongr
  calc _ = (|u - p| + |v - q|) / (S : ℝ) := by ring
    _ ≤ _ := this

namespace FBall

/-- The centre as a complex number. -/
noncomputable def cen (S : ℕ) (b : FBall) : ℂ := ⟨(b.re : ℝ) / S, (b.im : ℝ) / S⟩

/-- `z` lies in the ball. -/
def Contains (S : ℕ) (b : FBall) (z : ℂ) : Prop := ‖z - b.cen S‖ ≤ (b.rad : ℝ) / S

/-- An `ℓ¹` bound on the centre, in units of `1/S`. -/
def l1 (b : FBall) : Nat := b.re.natAbs + b.im.natAbs

@[simp] theorem cen_re (S : ℕ) (b : FBall) : (b.cen S).re = (b.re : ℝ) / S := rfl
@[simp] theorem cen_im (S : ℕ) (b : FBall) : (b.cen S).im = (b.im : ℝ) / S := rfl

theorem l1_cast (b : FBall) : (b.l1 : ℝ) = |(b.re : ℝ)| + |(b.im : ℝ)| := by
  unfold l1; push_cast; rw [natAbs_cast, natAbs_cast]

theorem norm_cen_le {S : ℕ} (hS : 0 < S) (b : FBall) : ‖b.cen S‖ ≤ (b.l1 : ℝ) / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [cen_re, cen_im, l1_cast, abs_div, abs_div, abs_of_pos hS', ← add_div]

theorem contains_cen {S : ℕ} (hS : 0 < S) (b : FBall) : b.Contains S (b.cen S) := by
  unfold Contains
  simp only [sub_self, norm_zero]
  positivity

/-- A ball with the same centre and a larger radius contains the same points. -/
theorem Contains.widen {S : ℕ} {b : FBall} {z : ℂ} (h : b.Contains S z) (k : Nat) (hS : 0 < S) :
    (⟨b.re, b.im, b.rad + k⟩ : FBall).Contains S z := by
  unfold Contains cen at *
  simp only [Nat.cast_add]
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have : (0 : ℝ) ≤ (k : ℝ) / S := by positivity
  rw [add_div]; linarith

theorem Contains.dist_le {S : ℕ} {b : FBall} {z : ℂ} (h : b.Contains S z) :
    ‖z - b.cen S‖ ≤ (b.rad : ℝ) / S := h

/-! ### Constants -/

/-- The ball `{0}`. -/
def zero : FBall := ⟨0, 0, 0⟩

/-- The ball `{n}` for an integer. -/
def ofInt (S : Nat) (n : Int) : FBall := ⟨n * S, 0, 0⟩

/-- `1`. -/
def one (S : Nat) : FBall := ofInt S 1

/-- The ball around `n/d` (rounded outward by one unit). -/
def ofFrac (S : Nat) (n : Int) (d : Nat) : FBall := ⟨(n * S) / (d : Int), 0, 1⟩

theorem zero_sound (S : ℕ) : zero.Contains S 0 := by
  have : zero.cen S = 0 := by apply Complex.ext <;> simp [cen, zero]
  unfold Contains
  rw [this]; simp [zero]

theorem ofInt_sound {S : ℕ} (hS : 0 < S) (n : Int) : (ofInt S n).Contains S (n : ℂ) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold Contains cen ofInt
  have : (⟨((n * S : Int) : ℝ) / S, ((0 : Int) : ℝ) / S⟩ : ℂ) = (n : ℂ) := by
    apply Complex.ext <;> simp <;> field_simp
  rw [this]; simp

theorem one_sound {S : ℕ} (hS : 0 < S) : (one S).Contains S 1 := by
  have := ofInt_sound hS 1
  simpa [one] using this

theorem ofFrac_sound {S : ℕ} (hS : 0 < S) (n : Int) {d : Nat} (hd : 0 < d) :
    (ofFrac S n d).Contains S ((n : ℂ) / (d : ℂ)) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := floorDiv_err (n * S) (d : Int) (by exact_mod_cast hd)
  unfold Contains cen ofFrac
  simp only [Nat.cast_one]
  have e : (n : ℂ) / (d : ℂ) =
      (⟨(((n * S : Int) : ℝ) / ((d : Int) : ℝ)) / S, 0⟩ : ℂ) := by
    apply Complex.ext
    · simp; field_simp
    · simp
  rw [e]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  rw [← sub_div]
  simp only [Int.cast_zero, zero_div, sub_self, abs_zero, add_zero]
  rw [abs_div, abs_of_pos hS']
  have h1 := h.le
  gcongr

/-! ### Linear operations -/

/-- Sum. -/
def add (a b : FBall) : FBall := ⟨a.re + b.re, a.im + b.im, a.rad + b.rad⟩

/-- Negation. -/
def neg (a : FBall) : FBall := ⟨-a.re, -a.im, a.rad⟩

/-- Difference. -/
def sub (a b : FBall) : FBall := add a (neg b)

/-- Multiplication by an integer. -/
def mulInt (k : Int) (a : FBall) : FBall := ⟨k * a.re, k * a.im, k.natAbs * a.rad⟩

theorem add_sound {S : ℕ} {a b : FBall} {z w : ℂ} (ha : a.Contains S z) (hb : b.Contains S w) :
    (add a b).Contains S (z + w) := by
  unfold Contains at *
  have e : z + w - (add a b).cen S = (z - a.cen S) + (w - b.cen S) := by
    apply Complex.ext <;> simp [add, cen] <;> ring
  rw [e]
  calc _ ≤ ‖z - a.cen S‖ + ‖w - b.cen S‖ := norm_add_le _ _
    _ ≤ (a.rad : ℝ) / S + (b.rad : ℝ) / S := add_le_add ha hb
    _ = _ := by simp [add]; ring

theorem neg_sound {S : ℕ} {a : FBall} {z : ℂ} (ha : a.Contains S z) :
    (neg a).Contains S (-z) := by
  unfold Contains at *
  have e : -z - (neg a).cen S = -(z - a.cen S) := by
    apply Complex.ext <;> simp [neg, cen] <;> ring
  rw [e, norm_neg]
  simpa [neg] using ha

theorem sub_sound {S : ℕ} {a b : FBall} {z w : ℂ} (ha : a.Contains S z) (hb : b.Contains S w) :
    (sub a b).Contains S (z - w) := by
  have := add_sound ha (neg_sound hb)
  simpa [sub, sub_eq_add_neg] using this

theorem mulInt_sound {S : ℕ} (k : Int) {a : FBall} {z : ℂ} (ha : a.Contains S z) :
    (mulInt k a).Contains S ((k : ℂ) * z) := by
  unfold Contains at *
  have e : (k : ℂ) * z - (mulInt k a).cen S = (k : ℂ) * (z - a.cen S) := by
    apply Complex.ext <;> simp [mulInt, cen] <;> ring
  rw [e, norm_mul]
  have hk : ‖(k : ℂ)‖ = (k.natAbs : ℝ) := by
    rw [natAbs_cast]; simp
  rw [hk]
  simp only [mulInt, Nat.cast_mul]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

/-- Division by a positive natural number (outward). -/
def scaleDiv (d : Nat) (a : FBall) : FBall :=
  ⟨a.re / (d : Int), a.im / (d : Int), ceilDiv a.rad d + 2⟩

theorem scaleDiv_sound {S : ℕ} (hS : 0 < S) {d : Nat} (hd : 0 < d) {a : FBall} {z : ℂ}
    (ha : a.Contains S z) : (scaleDiv d a).Contains S (z / (d : ℂ)) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold Contains at *
  have hdi : (0 : Int) < (d : Int) := by exact_mod_cast hd
  have h1 := floorDiv_err a.re (d : Int) hdi
  have h2 := floorDiv_err a.im (d : Int) hdi
  have hr := norm_round_le hS ((a.re : ℝ) / d) ((a.im : ℝ) / d) (a.re / (d : Int))
    (a.im / (d : Int)) (by simpa using h1.le) (by simpa using h2.le)
  have e : z / (d : ℂ) - (scaleDiv d a).cen S =
      (z - a.cen S) / (d : ℂ) +
        ((⟨((a.re : ℝ) / d) / S, ((a.im : ℝ) / d) / S⟩ : ℂ) -
          ⟨((a.re / (d : Int) : Int) : ℝ) / S, ((a.im / (d : Int) : Int) : ℝ) / S⟩) := by
    apply Complex.ext
    · simp [scaleDiv, cen]; field_simp; ring
    · simp [scaleDiv, cen]; field_simp; ring
  rw [e]
  have hz : ‖(z - a.cen S) / (d : ℂ)‖ ≤ ((ceilDiv a.rad d : ℕ) : ℝ) / S := by
    rw [norm_div]
    have : ‖(d : ℂ)‖ = d := by simp
    rw [this, div_le_iff₀ hd']
    have hc := ceilDiv_ge a.rad hd
    have hc2 := (div_le_iff₀ hd').1 hc
    have : (a.rad : ℝ) / S ≤ ((ceilDiv a.rad d : ℕ) : ℝ) * d / S := by gcongr
    have e3 : ((ceilDiv a.rad d : ℕ) : ℝ) / S * d = ((ceilDiv a.rad d : ℕ) : ℝ) * d / S := by ring
    linarith
  calc _ ≤ ‖(z - a.cen S) / (d : ℂ)‖ + ‖(⟨((a.re : ℝ) / d) / S, ((a.im : ℝ) / d) / S⟩ : ℂ) -
          ⟨((a.re / (d : Int) : Int) : ℝ) / S, ((a.im / (d : Int) : Int) : ℝ) / S⟩‖ :=
        norm_add_le _ _
    _ ≤ ((ceilDiv a.rad d : ℕ) : ℝ) / S + 2 / S := add_le_add hz hr
    _ = _ := by simp only [scaleDiv, Nat.cast_add, Nat.cast_ofNat]; ring

/-! ### Multiplication -/

/-- Product. The centre is rounded by floor division (error below `2` units), the radius bounds
`|c₁| r₂ + |c₂| r₁ + r₁ r₂` with `|c| ≤ l1/S`. -/

def mul (S : Nat) (a b : FBall) : FBall :=
  ⟨(a.re * b.re - a.im * b.im) / (S : Int), (a.re * b.im + a.im * b.re) / (S : Int),
    ceilDiv (a.l1 * b.rad + b.l1 * a.rad + a.rad * b.rad) S + 2⟩

theorem mul_sound {S : ℕ} (hS : 0 < S) {a b : FBall} {z w : ℂ}
    (ha : a.Contains S z) (hb : b.Contains S w) : (mul S a b).Contains S (z * w) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold Contains at ha hb ⊢
  have hSi : (0 : Int) < (S : Int) := by exact_mod_cast hS
  have h1 := floorDiv_err (a.re * b.re - a.im * b.im) (S : Int) hSi
  have h2 := floorDiv_err (a.re * b.im + a.im * b.re) (S : Int) hSi
  push_cast at h1 h2
  have hrnd : ‖a.cen S * b.cen S - (mul S a b).cen S‖ ≤ 2 / S := by
    have e : a.cen S * b.cen S - (mul S a b).cen S =
        (⟨(((a.re : ℝ) * b.re - (a.im : ℝ) * b.im) / S) / S,
          (((a.re : ℝ) * b.im + (a.im : ℝ) * b.re) / S) / S⟩ : ℂ) -
        ⟨(((a.re * b.re - a.im * b.im) / (S : Int) : Int) : ℝ) / S,
          (((a.re * b.im + a.im * b.re) / (S : Int) : Int) : ℝ) / S⟩ := by
      apply Complex.ext
      · simp [cen, mul]; field_simp
      · simp [cen, mul]; field_simp
    rw [e]
    exact norm_round_le hS _ _ _ _ (by simpa using h1.le) (by simpa using h2.le)
  have e : z * w - (mul S a b).cen S =
      a.cen S * (w - b.cen S) + (z - a.cen S) * b.cen S + (z - a.cen S) * (w - b.cen S) +
        (a.cen S * b.cen S - (mul S a b).cen S) := by ring
  have na := norm_cen_le hS a
  have nb := norm_cen_le hS b
  have hra : (0 : ℝ) ≤ (a.rad : ℝ) / S := by positivity
  have hrb : (0 : ℝ) ≤ (b.rad : ℝ) / S := by positivity
  have t1 : ‖a.cen S * (w - b.cen S)‖ ≤ (a.l1 : ℝ) / S * ((b.rad : ℝ) / S) := by
    rw [norm_mul]; exact mul_le_mul na hb (norm_nonneg _) (by positivity)
  have t2 : ‖(z - a.cen S) * b.cen S‖ ≤ (a.rad : ℝ) / S * ((b.l1 : ℝ) / S) := by
    rw [norm_mul]; exact mul_le_mul ha nb (norm_nonneg _) hra
  have t3 : ‖(z - a.cen S) * (w - b.cen S)‖ ≤ (a.rad : ℝ) / S * ((b.rad : ℝ) / S) := by
    rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) hra
  have hT := ceilDiv_ge (a.l1 * b.rad + b.l1 * a.rad + a.rad * b.rad) hS
  push_cast at hT
  rw [e]
  have n4 := norm_add_le (a.cen S * (w - b.cen S) + (z - a.cen S) * b.cen S +
    (z - a.cen S) * (w - b.cen S)) (a.cen S * b.cen S - (mul S a b).cen S)
  have n3 := norm_add_le (a.cen S * (w - b.cen S) + (z - a.cen S) * b.cen S)
    ((z - a.cen S) * (w - b.cen S))
  have n2 := norm_add_le (a.cen S * (w - b.cen S)) ((z - a.cen S) * b.cen S)
  have hrad : (a.l1 : ℝ) / S * ((b.rad : ℝ) / S) + (a.rad : ℝ) / S * ((b.l1 : ℝ) / S) +
      (a.rad : ℝ) / S * ((b.rad : ℝ) / S) ≤
      (((ceilDiv (a.l1 * b.rad + b.l1 * a.rad + a.rad * b.rad) S : ℕ) : ℝ)) / S := by
    have e2 : (a.l1 : ℝ) / S * ((b.rad : ℝ) / S) + (a.rad : ℝ) / S * ((b.l1 : ℝ) / S) +
        (a.rad : ℝ) / S * ((b.rad : ℝ) / S) =
        (((a.l1 : ℝ) * b.rad + b.l1 * a.rad + (a.rad : ℝ) * b.rad) / S) / S := by
      field_simp
    rw [e2]
    gcongr
  have : ((mul S a b).rad : ℝ) / S =
      (((ceilDiv (a.l1 * b.rad + b.l1 * a.rad + a.rad * b.rad) S : ℕ) : ℝ)) / S + 2 / S := by
    simp only [mul, Nat.cast_add, Nat.cast_ofNat]; ring
  rw [this]
  linarith

/-! ### Powers -/

/-- `b ^ n`, structural in `n`. -/
def pow (S : Nat) (b : FBall) : Nat → FBall
  | 0 => one S
  | n + 1 => mul S b (pow S b n)

theorem pow_sound {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (hb : b.Contains S z) :
    ∀ n : Nat, (pow S b n).Contains S (z ^ n)
  | 0 => by simpa [pow] using one_sound hS
  | n + 1 => by
      have := mul_sound hS hb (pow_sound hS hb n)
      simpa [pow, pow_succ'] using this

/-! ### Certified sign facts -/

/-- The ball avoids the closed negative real axis (and so `0`): the real part, or the imaginary
part, is larger in absolute value than the radius. -/
def offCut (b : FBall) : Bool :=
  decide ((b.rad : Int) < b.re) || decide (b.rad < b.im.natAbs)

theorem offCut_sound {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (hz : b.Contains S z)
    (h : offCut b = true) : z ∈ Complex.slitPlane := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold Contains at hz
  have hre := (Complex.abs_re_le_norm (z - b.cen S)).trans hz
  have him := (Complex.abs_im_le_norm (z - b.cen S)).trans hz
  rw [Complex.mem_slitPlane_iff]
  unfold offCut at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · left
    have h' : (b.rad : ℝ) < b.re := by exact_mod_cast h
    have : (b.rad : ℝ) / S < (b.re : ℝ) / S := by gcongr
    have h3 := (abs_le.1 hre).1
    simp only [Complex.sub_re, cen_re] at h3
    linarith
  · right
    have h' : (b.rad : ℝ) < |(b.im : ℝ)| := by rw [← natAbs_cast]; exact_mod_cast h
    have hlt : (b.rad : ℝ) / S < |(b.im : ℝ)| / S := by gcongr
    intro hz0
    have h3 : |(z - b.cen S).im| = |(b.im : ℝ)| / S := by
      simp only [Complex.sub_im, cen_im, hz0, zero_sub, abs_neg, abs_div, abs_of_pos hS']
    have h4 : |(b.im : ℝ)| / S ≤ (b.rad : ℝ) / S := by rw [← h3]; exact him
    linarith

end FBall

end CatalanCore.Uniform.Decay.Machine.Eval
