module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Integer interval arithmetic over ℝ at the scale `S = 2^48`

Design reused from the archived `CatalanMeasure/Cert/IvEval.lean` (LEAN-INTERVAL-EVAL): an integer
interval `[lo, hi]` encloses `x` at scale `S` when `lo ≤ x S ≤ hi`; every operation rounds outwards.
Here the enclosed values are real numbers (the archived lemmas are over ℚ).
-/

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.Eval

/-- The fixed-point scale. -/
def S : ℕ := 2 ^ 48

theorem S_pos : 0 < S := by unfold S; positivity

structure Iv where
  lo : ℤ
  hi : ℤ

/-- `I` encloses `x` at scale `T`. -/
def EncT (T : ℕ) (I : Iv) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x * T ∧ x * T ≤ (I.hi : ℝ)

abbrev Enc (I : Iv) (x : ℝ) : Prop := EncT S I x

def fdiv (a : ℤ) (d : ℕ) : ℤ := a / (d : ℤ)
def cdiv (a : ℤ) (d : ℕ) : ℤ := -((-a) / (d : ℤ))

theorem fdiv_mul_le (a : ℤ) {d : ℕ} (hd : 0 < d) : ((fdiv a d : ℤ) : ℝ) * d ≤ a := by
  have h : a / (d : ℤ) * (d : ℤ) ≤ a := Int.ediv_mul_le a (by exact_mod_cast hd.ne')
  unfold fdiv
  exact_mod_cast h

theorem le_cdiv_mul (a : ℤ) {d : ℕ} (hd : 0 < d) : (a : ℝ) ≤ ((cdiv a d : ℤ) : ℝ) * d := by
  have h : -a / (d : ℤ) * (d : ℤ) ≤ -a := Int.ediv_mul_le (-a) (by exact_mod_cast hd.ne')
  have h' : ((-a / (d : ℤ) : ℤ) : ℝ) * d ≤ -(a : ℝ) := by exact_mod_cast h
  unfold cdiv
  push_cast
  linarith

theorem fdiv_le_div {a : ℤ} {d : ℕ} (hd : 0 < d) {y : ℝ} (h : (a : ℝ) ≤ y) :
    ((fdiv a d : ℤ) : ℝ) ≤ y / d := by
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact (fdiv_mul_le a hd).trans h

theorem div_le_cdiv {a : ℤ} {d : ℕ} (hd : 0 < d) {y : ℝ} (h : y ≤ (a : ℝ)) :
    y / d ≤ ((cdiv a d : ℤ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  exact h.trans (le_cdiv_mul a hd)

/-! ### Operations -/

def Iv.add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def Iv.neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩

/-- division by a positive integer, any scale. -/
def Iv.divN (I : Iv) (m : ℕ) : Iv := ⟨fdiv I.lo m, cdiv I.hi m⟩

/-- multiplication by a natural constant. -/
def Iv.mulN (I : Iv) (g : ℕ) : Iv := ⟨I.lo * g, I.hi * g⟩

/-- product at scale `S*S`; correct when the second factor is nonnegative. -/
def Iv.mulRaw (I J : Iv) : Iv :=
  ⟨if 0 ≤ I.lo then I.lo * J.lo else I.lo * J.hi,
   if 0 ≤ I.hi then I.hi * J.hi else I.hi * J.lo⟩

/-- `x * y / d` at scale `S`. -/
def Iv.mulDivN (I J : Iv) (d : ℕ) : Iv := (I.mulRaw J).divN (S * d)

theorem enc_add {T : ℕ} {I J : Iv} {x y : ℝ} (hI : EncT T I x) (hJ : EncT T J y) :
    EncT T (I.add J) (x + y) := by
  obtain ⟨h1, h2⟩ := hI
  obtain ⟨h3, h4⟩ := hJ
  constructor <;> simp only [Iv.add] <;> push_cast <;> nlinarith

theorem enc_neg {T : ℕ} {I : Iv} {x : ℝ} (h : EncT T I x) : EncT T I.neg (-x) := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> simp only [Iv.neg] <;> push_cast <;> nlinarith

theorem enc_divN {T : ℕ} {I : Iv} {x : ℝ} (h : EncT T I x) {m : ℕ} (hm : 0 < m) :
    EncT T (I.divN m) (x / m) := by
  obtain ⟨h1, h2⟩ := h
  have e : x / m * T = x * T / m := by ring
  refine ⟨?_, ?_⟩ <;> simp only [Iv.divN, e]
  · exact fdiv_le_div hm h1
  · exact div_le_cdiv hm h2

theorem enc_mulN {T : ℕ} {I : Iv} {x : ℝ} (h : EncT T I x) (g : ℕ) :
    EncT T (I.mulN g) (x * g) := by
  obtain ⟨h1, h2⟩ := h
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  constructor <;> simp only [Iv.mulN] <;> push_cast
  · nlinarith
  · nlinarith

theorem enc_mulRaw {I J : Iv} {x y : ℝ} (hI : Enc I x) (hJ : Enc J y) (hJ0 : 0 ≤ J.lo) :
    EncT (S * S) (I.mulRaw J) (x * y) := by
  obtain ⟨h1, h2⟩ := hI
  obtain ⟨h3, h4⟩ := hJ
  have hJ0' : (0 : ℝ) ≤ J.lo := by exact_mod_cast hJ0
  have hy : 0 ≤ y * S := le_trans hJ0' h3
  have e : x * y * ((S * S : ℕ) : ℝ) = (x * S) * (y * S) := by push_cast; ring
  rw [EncT, e]
  set X := x * (S : ℝ)
  set Y := y * (S : ℝ)
  refine ⟨?_, ?_⟩
  · simp only [Iv.mulRaw]
    split_ifs with ha
    · have ha' : (0 : ℝ) ≤ I.lo := by exact_mod_cast ha
      push_cast
      nlinarith [mul_le_mul h1 h3 hJ0' (le_trans ha' h1)]
    · have ha' : (I.lo : ℝ) < 0 := by exact_mod_cast (not_le.mp ha)
      push_cast
      nlinarith [mul_nonneg hy (sub_nonneg.2 h1), mul_nonneg (neg_nonneg.2 ha'.le) (sub_nonneg.2 h4)]
  · simp only [Iv.mulRaw]
    split_ifs with ha
    · have ha' : (0 : ℝ) ≤ I.hi := by exact_mod_cast ha
      push_cast
      nlinarith [mul_nonneg hy (sub_nonneg.2 h2), mul_nonneg ha' (sub_nonneg.2 h4)]
    · have ha' : (I.hi : ℝ) < 0 := by exact_mod_cast (not_le.mp ha)
      push_cast
      nlinarith [mul_nonneg hy (sub_nonneg.2 h2), mul_nonneg (neg_nonneg.2 ha'.le) (sub_nonneg.2 h3)]

theorem enc_mulDivN {I J : Iv} {x y : ℝ} (hI : Enc I x) (hJ : Enc J y) (hJ0 : 0 ≤ J.lo)
    {d : ℕ} (hd : 0 < d) : Enc (I.mulDivN J d) (x * y / d) := by
  have h := enc_divN (enc_mulRaw hI hJ hJ0) (m := S * d) (Nat.mul_pos S_pos hd)
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have e : x * y / (d : ℝ) * (S : ℝ) = x * y / ((S * d : ℕ) : ℝ) * ((S * S : ℕ) : ℝ) := by
    push_cast
    field_simp
  show EncT S _ _
  unfold EncT at h ⊢
  rw [e]
  exact h

end CatalanCore.Uniform.Content.Generic.Eval
