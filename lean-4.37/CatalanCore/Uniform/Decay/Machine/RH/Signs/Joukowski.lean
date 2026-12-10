module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Powers

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex

/-- Squaring the continued half power removes its cut. -/
theorem upperCpow_half_sq (z : ℂ) : upperCpow (1 / 2) z ^ 2 = z := by
  have hp (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  simp only [upperCpow, mul_pow, hp]
  simp [← mul_assoc]

namespace Beta

/-- The root with its cut moved below the upper half plane. -/
noncomputable def sqUpper (z : ℂ) : ℂ :=
  upperCpow (1 / 2) (z - 1) * upperCpow (1 / 2) (z + 1)

theorem sqUpper_eq_sq {z : ℂ} (hz : 0 ≤ z.im) : sqUpper z = sq z := by
  rw [sqUpper, sq, upperCpow_eq (z := z - 1) (by simpa using hz),
    upperCpow_eq (z := z + 1) (by simpa using hz)]

theorem sqUpper_sq (z : ℂ) : sqUpper z ^ 2 = z ^ 2 - 1 := by
  simp only [sqUpper, mul_pow, upperCpow_half_sq]
  ring

theorem sqUpper_ne_zero {z : ℂ} (hm : z ≠ -1) (hp : z ≠ 1) : sqUpper z ≠ 0 := by
  intro h
  have hs := sqUpper_sq z
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  have he : (z - 1) * (z + 1) = 0 := by linear_combination -hs
  rcases mul_eq_zero.mp he with h | h
  · exact hp (sub_eq_zero.mp h)
  · exact hm (eq_neg_of_add_eq_zero_left h)

theorem analyticAt_sqUpper {z : ℂ}
    (hm : -I * (z - 1) ∈ slitPlane) (hp : -I * (z + 1) ∈ slitPlane) :
    AnalyticAt ℂ sqUpper z := by
  have ha (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z) (h : -I * f z ∈ slitPlane) :
      AnalyticAt ℂ (fun w => upperCpow (1 / 2) (f w)) z :=
    analyticAt_const.mul ((analyticAt_const.mul hf).cpow analyticAt_const h)
  exact (ha _ (analyticAt_id.sub analyticAt_const) hm).mul
    (ha _ (analyticAt_id.add analyticAt_const) hp)

theorem hasDerivAt_sqUpper {z : ℂ}
    (hm : -I * (z - 1) ∈ slitPlane) (hp : -I * (z + 1) ∈ slitPlane)
    (hz : sqUpper z ≠ 0) : HasDerivAt sqUpper (z / sqUpper z) z := by
  have hd := (analyticAt_sqUpper hm hp).differentiableAt.hasDerivAt
  have he : 2 * sqUpper z * deriv sqUpper z = 2 * z := by
    have hh := hd.pow 2
    have heq : (fun w => sqUpper w ^ 2) = (fun w => w ^ 2 - 1) := funext sqUpper_sq
    change HasDerivAt (fun w : ℂ => sqUpper w ^ 2) _ z at hh
    rw [heq] at hh
    have hdpoly := ((hasDerivAt_id z).pow 2).sub_const 1
    simpa using hh.unique hdpoly
  convert hd using 1
  symm
  apply (eq_div_iff hz).2
  linear_combination he / 2

/-- The upper branch of the Joukowski preimage is never zero. -/
theorem add_sqUpper_ne_zero (z : ℂ) : z + sqUpper z ≠ 0 := by
  intro h
  have hs := sqUpper_sq z
  have he : sqUpper z = -z := eq_neg_of_add_eq_zero_right h
  rw [he] at hs
  have hbad : (1 : ℂ) = 0 := by linear_combination hs
  exact one_ne_zero hbad

end Beta
end CatalanCore.Uniform.Decay.Machine.RH


