module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.JumpLog

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Complex

theorem sqrt_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.sqrt (-z) = -I * Complex.sqrt z := by
  have hne : z ≠ 0 := by intro h; exact hz.ne' (by simp [h])
  unfold Complex.sqrt
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr hne), cpow_def_of_ne_zero hne,
    log_neg_of_im_pos hz]
  rw [show (log z - (Real.pi : ℂ) * I) * (2 : ℂ)⁻¹ =
      log z * (2 : ℂ)⁻¹ + (-(Real.pi : ℂ) / 2 * I) by ring,
    exp_add, exp_neg_pi_div_two_mul_I]
  ring

theorem sqrt_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.sqrt (-z) = I * Complex.sqrt z := by
  have hne : z ≠ 0 := by intro h; exact hz.ne (by simp [h])
  unfold Complex.sqrt
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr hne), cpow_def_of_ne_zero hne,
    log_neg_of_im_neg hz]
  rw [show (log z + (Real.pi : ℂ) * I) * (2 : ℂ)⁻¹ =
      log z * (2 : ℂ)⁻¹ + ((Real.pi : ℂ) / 2 * I) by ring,
    exp_add, exp_pi_div_two_mul_I]
  ring

noncomputable def cutSq (τ : ℂ) : ℂ := I * Complex.sqrt (1 - τ) * Complex.sqrt (τ + 1)
noncomputable def negativeSq (τ : ℂ) : ℂ := -Complex.sqrt (1 - τ) * Complex.sqrt (-1 - τ)

theorem sq_eq_sqrt (τ : ℂ) : sq τ = Complex.sqrt (τ - 1) * Complex.sqrt (τ + 1) := by
  simp only [sq, Complex.sqrt, one_div]

theorem sq_upper (τ : ℂ) (hτ : 0 < τ.im) : sq τ = cutSq τ := by
  rw [sq_eq_sqrt, show τ - 1 = -(1 - τ) by ring,
    sqrt_neg_of_im_neg (show (1 - τ).im < 0 by simp only [sub_im, one_im]; linarith)]
  rfl

theorem sq_lower (τ : ℂ) (hτ : τ.im < 0) : sq τ = -cutSq τ := by
  rw [sq_eq_sqrt, show τ - 1 = -(1 - τ) by ring,
    sqrt_neg_of_im_pos (show 0 < (1 - τ).im by simp only [sub_im, one_im]; linarith)]
  unfold cutSq
  ring

theorem sq_eq_negativeSq_upper (τ : ℂ) (hτ : 0 < τ.im) : sq τ = negativeSq τ := by
  rw [sq_eq_sqrt, show τ - 1 = -(1 - τ) by ring,
    show τ + 1 = -(-1 - τ) by ring,
    sqrt_neg_of_im_neg (show (1 - τ).im < 0 by simp only [sub_im, one_im]; linarith),
    sqrt_neg_of_im_neg (show (-1 - τ).im < 0 by simp; linarith)]
  unfold negativeSq
  linear_combination (Complex.sqrt (1 - τ) * Complex.sqrt (-1 - τ)) * Complex.I_sq

theorem sq_eq_negativeSq_lower (τ : ℂ) (hτ : τ.im < 0) : sq τ = negativeSq τ := by
  rw [sq_eq_sqrt, show τ - 1 = -(1 - τ) by ring,
    show τ + 1 = -(-1 - τ) by ring,
    sqrt_neg_of_im_pos (show 0 < (1 - τ).im by simp only [sub_im, one_im]; linarith),
    sqrt_neg_of_im_pos (show 0 < (-1 - τ).im by simp; linarith)]
  unfold negativeSq
  linear_combination (Complex.sqrt (1 - τ) * Complex.sqrt (-1 - τ)) * Complex.I_sq

theorem analyticAt_sqrt_comp {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hs : f x ∈ slitPlane) : AnalyticAt ℂ (fun z => Complex.sqrt (f z)) x := by
  change AnalyticAt ℂ (fun z => f z ^ (2⁻¹ : ℂ)) x
  exact hf.cpow analyticAt_const hs

theorem analyticAt_cutSq {x : ℝ} (hx : -1 < x ∧ x < 1) :
    AnalyticAt ℂ cutSq (x : ℂ) := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ => Complex.sqrt (1 - z)) (x : ℂ) :=
    analyticAt_sqrt_comp (analyticAt_const.sub analyticAt_id) (Or.inl (by simp; linarith [hx.2]))
  have h₂ : AnalyticAt ℂ (fun z : ℂ => Complex.sqrt (z + 1)) (x : ℂ) :=
    analyticAt_sqrt_comp (analyticAt_id.add analyticAt_const) (Or.inl (by simp; linarith [hx.1]))
  exact (analyticAt_const.mul h₁).mul h₂

theorem analyticAt_negativeSq {x : ℝ} (hx : x < -1) :
    AnalyticAt ℂ negativeSq (x : ℂ) := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ => Complex.sqrt (1 - z)) (x : ℂ) :=
    analyticAt_sqrt_comp (analyticAt_const.sub analyticAt_id) (Or.inl (by simp; linarith))
  have h₂ : AnalyticAt ℂ (fun z : ℂ => Complex.sqrt (-1 - z)) (x : ℂ) :=
    analyticAt_sqrt_comp (analyticAt_const.sub analyticAt_id) (Or.inl (by simp; linarith))
  exact h₁.neg.mul h₂

#print axioms sq_upper
#print axioms sq_eq_negativeSq_lower
#print axioms analyticAt_cutSq

end CatalanCore.Uniform.Decay.Machine.RH.Beta
