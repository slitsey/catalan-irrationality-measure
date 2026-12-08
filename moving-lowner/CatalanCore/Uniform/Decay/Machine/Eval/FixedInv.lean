module

public import CatalanCore.Uniform.Decay.Machine.Eval.FixedBall

@[expose] public section

/-!
# DF05 evaluator, ev-core: inverse and division with a certified nonzero check

`inv? S b` is `none` unless the radius is smaller than `m = max |re| |im|` (so the ball avoids
`0`). The centre is `conj(c)/|c|²` by integer floor division, the radius bounds
`|1/z - 1/c| = |c - z| / (|z||c|)` using `|c| ≥ m/S` and `|z| ≥ (m - rad)/S`.
No square root, no witness.
-/

namespace CatalanCore.Uniform.Decay.Machine.Eval

namespace FBall

/-- `max |re| |im|`, a lower bound for the modulus of the centre in units of `1/S`. -/
def m (b : FBall) : Nat := max b.re.natAbs b.im.natAbs

/-- The ball avoids `0`: a computed Boolean check. -/
def ne0 (b : FBall) : Bool := decide (b.rad < b.m)

theorem m_cast (b : FBall) : (b.m : ℝ) = max |(b.re : ℝ)| |(b.im : ℝ)| := by
  unfold m; rw [Nat.cast_max, natAbs_cast, natAbs_cast]

theorem le_norm_cen {S : ℕ} (hS : 0 < S) (b : FBall) : (b.m : ℝ) / S ≤ ‖b.cen S‖ := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [m_cast, div_le_iff₀ hS']
  have h1 := Complex.abs_re_le_norm (b.cen S)
  have h2 := Complex.abs_im_le_norm (b.cen S)
  rw [cen_re, abs_div, abs_of_pos hS', div_le_iff₀ hS'] at h1
  rw [cen_im, abs_div, abs_of_pos hS', div_le_iff₀ hS'] at h2
  exact max_le h1 h2

theorem ne0_sound {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (hz : b.Contains S z)
    (h : ne0 b = true) : z ≠ 0 := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold ne0 at h
  have hlt : (b.rad : ℝ) < b.m := by exact_mod_cast (of_decide_eq_true h)
  have hc := le_norm_cen hS b
  unfold Contains at hz
  intro hz0
  rw [hz0, zero_sub, norm_neg] at hz
  have : (b.rad : ℝ) / S < (b.m : ℝ) / S := by gcongr
  linarith

/-- Inverse; `none` when the ball is not certified away from `0`. -/

def inv? (S : Nat) (b : FBall) : Option FBall :=
  if b.rad < b.m then
    some ⟨((S : Int) * S * b.re) / (b.re * b.re + b.im * b.im),
      (-((S : Int) * S * b.im)) / (b.re * b.re + b.im * b.im),
      ceilDiv (b.rad * S * S) ((b.m - b.rad) * b.m) + 2⟩
  else none

theorem inv?_sound {S : ℕ} (hS : 0 < S) {b r : FBall} {z : ℂ} (hz : b.Contains S z)
    (h : inv? S b = some r) : z ≠ 0 ∧ r.Contains S z⁻¹ := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold inv? at h
  by_cases hlt : b.rad < b.m
  · rw [if_pos hlt] at h
    obtain rfl := Option.some.inj h
    have hltr : (b.rad : ℝ) < b.m := by exact_mod_cast hlt
    have hc := le_norm_cen hS b
    have hz' := hz
    unfold Contains at hz'
    have hmpos : (0 : ℝ) < b.m := lt_of_le_of_lt (Nat.cast_nonneg _) hltr
    have hcpos : 0 < ‖b.cen S‖ := lt_of_lt_of_le (by positivity) hc
    have hc0 : b.cen S ≠ 0 := norm_pos_iff.1 hcpos
    have hzlow : ((b.m : ℝ) - b.rad) / S ≤ ‖z‖ := by
      have h1 : ‖b.cen S‖ ≤ ‖z‖ + ‖z - b.cen S‖ := by
        have := norm_sub_le (z) (z - b.cen S)
        simpa using this
      have : (b.rad : ℝ) / S ≤ (b.rad : ℝ) / S := le_rfl
      rw [sub_div]; linarith
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by
      apply div_pos _ hS'; linarith) hzlow
    have hz0 : z ≠ 0 := norm_pos_iff.1 hzpos
    refine ⟨hz0, ?_⟩
    -- the exact inverse of the centre
    have hNpos : (0 : ℝ) < (b.re : ℝ) * b.re + (b.im : ℝ) * b.im := by
      have := Complex.normSq_pos.2 hc0
      rw [Complex.normSq_apply, cen_re, cen_im] at this
      have e : (b.re : ℝ) * b.re + (b.im : ℝ) * b.im =
          (S : ℝ) ^ 2 * ((b.re : ℝ) / S * ((b.re : ℝ) / S) + (b.im : ℝ) / S * ((b.im : ℝ) / S)) := by
        field_simp
      rw [e]; positivity
    have hNi : (0 : Int) < b.re * b.re + b.im * b.im := by exact_mod_cast hNpos
    have h1 := floorDiv_err ((S : Int) * S * b.re) (b.re * b.re + b.im * b.im) hNi
    have h2 := floorDiv_err (-((S : Int) * S * b.im)) (b.re * b.re + b.im * b.im) hNi
    push_cast at h1 h2
    have hinv : (b.cen S)⁻¹ =
        (⟨(((S : ℝ) * S * b.re) / ((b.re : ℝ) * b.re + (b.im : ℝ) * b.im)) / S,
          ((-((S : ℝ) * S * b.im)) / ((b.re : ℝ) * b.re + (b.im : ℝ) * b.im)) / S⟩ : ℂ) := by
      apply Complex.ext
      · rw [Complex.inv_re, Complex.normSq_apply]
        simp only [cen_re, cen_im]
        field_simp
      · rw [Complex.inv_im, Complex.normSq_apply]
        simp only [cen_re, cen_im]
        field_simp
    have hrnd := norm_round_le hS (((S : ℝ) * S * b.re) / ((b.re : ℝ) * b.re + (b.im : ℝ) * b.im))
      ((-((S : ℝ) * S * b.im)) / ((b.re : ℝ) * b.re + (b.im : ℝ) * b.im))
      (((S : Int) * S * b.re) / (b.re * b.re + b.im * b.im))
      ((-((S : Int) * S * b.im)) / (b.re * b.re + b.im * b.im))
      (by simpa using h1.le) (by simpa using h2.le)
    -- the error of replacing z by the centre
    have hdiff : ‖z⁻¹ - (b.cen S)⁻¹‖ ≤ (b.rad : ℝ) * S / (((b.m : ℝ) - b.rad) * b.m) := by
      have e : z⁻¹ - (b.cen S)⁻¹ = (b.cen S - z) / (z * b.cen S) := by
        field_simp
      rw [e, norm_div, norm_mul, norm_sub_rev]
      have hz1 : ((b.m : ℝ) - b.rad) / S ≤ ‖z‖ := hzlow
      have hden : 0 < ((b.m : ℝ) - b.rad) / S * ((b.m : ℝ) / S) := by
        apply mul_pos _ (by positivity); apply div_pos _ hS'; linarith
      calc ‖z - b.cen S‖ / (‖z‖ * ‖b.cen S‖)
          ≤ ((b.rad : ℝ) / S) / (((b.m : ℝ) - b.rad) / S * ((b.m : ℝ) / S)) := by gcongr
        _ = _ := by field_simp
    have hmr : ((b.m - b.rad : ℕ) : ℝ) = (b.m : ℝ) - b.rad := Nat.cast_sub hlt.le
    have hpos : 0 < (b.m - b.rad) * b.m := Nat.mul_pos (Nat.sub_pos_of_lt hlt)
      (lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hcd := ceilDiv_ge (b.rad * S * S) hpos
    push_cast at hcd
    rw [hmr] at hcd
    unfold Contains
    have hfinal : (b.rad : ℝ) * S / (((b.m : ℝ) - b.rad) * b.m) ≤
        ((ceilDiv (b.rad * S * S) ((b.m - b.rad) * b.m) : ℕ) : ℝ) / S := by
      rw [le_div_iff₀ hS']
      have : (b.rad : ℝ) * S / (((b.m : ℝ) - b.rad) * b.m) * S =
          (b.rad : ℝ) * S * S / (((b.m : ℝ) - b.rad) * b.m) := by ring
      rw [this]; exact hcd
    have hsum : z⁻¹ - (⟨(((S : Int) * S * b.re) / (b.re * b.re + b.im * b.im) : Int),
        ((-((S : Int) * S * b.im)) / (b.re * b.re + b.im * b.im) : Int),
        ceilDiv (b.rad * S * S) ((b.m - b.rad) * b.m) + 2⟩ : FBall).cen S =
        (z⁻¹ - (b.cen S)⁻¹) + ((b.cen S)⁻¹ - (⟨(((S : Int) * S * b.re) /
          (b.re * b.re + b.im * b.im) : Int), ((-((S : Int) * S * b.im)) /
          (b.re * b.re + b.im * b.im) : Int), ceilDiv (b.rad * S * S) ((b.m - b.rad) * b.m) + 2⟩
          : FBall).cen S) := by ring
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    have hr2 : ‖(b.cen S)⁻¹ - (⟨(((S : Int) * S * b.re) / (b.re * b.re + b.im * b.im) : Int),
        ((-((S : Int) * S * b.im)) / (b.re * b.re + b.im * b.im) : Int),
        ceilDiv (b.rad * S * S) ((b.m - b.rad) * b.m) + 2⟩ : FBall).cen S‖ ≤ 2 / S := by
      rw [hinv]; exact hrnd
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [add_div]
    linarith
  · rw [if_neg hlt] at h
    exact absurd h (by simp)

/-- Division. -/
def div? (S : Nat) (a b : FBall) : Option FBall := (inv? S b).map (mul S a)

theorem div?_sound {S : ℕ} (hS : 0 < S) {a b r : FBall} {z w : ℂ} (ha : a.Contains S z)
    (hb : b.Contains S w) (h : div? S a b = some r) : w ≠ 0 ∧ r.Contains S (z / w) := by
  unfold div? at h
  cases hi : inv? S b with
  | none => rw [hi] at h; simp at h
  | some i =>
    rw [hi] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨hw, hiw⟩ := inv?_sound hS hb hi
    refine ⟨hw, ?_⟩
    rw [← h, div_eq_mul_inv]
    exact mul_sound hS ha hiw

end FBall

end CatalanCore.Uniform.Decay.Machine.Eval
