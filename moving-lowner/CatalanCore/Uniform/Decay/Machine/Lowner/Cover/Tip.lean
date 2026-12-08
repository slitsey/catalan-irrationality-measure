module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Critical

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

/-- Deck-even analytic data have zero derivative at the fixed point. -/
theorem deriv_I_eq_zero_of_deck_even {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f I)
    (heven : ∀ w ∈ upper, f (deck w) = f w) : deriv f I = 0 := by
  have hfd : HasDerivAt f (deriv f I) (deck I) := by simpa only [deck_I] using hf.hasDerivAt
  have hh := hfd.comp I (hasDerivAt_deck I_mem_upper)
  have he : f =ᶠ[𝓝 I] (fun w => f (deck w)) := by
    filter_upwards [upper_open.mem_nhds I_mem_upper] with w hw
    exact (heven w hw).symm
  have hd := (hh.congr_of_eventuallyEq he).unique hf.hasDerivAt
  simp only [Complex.inv_I, neg_sq, Complex.I_sq, mul_neg, mul_one] at hd
  linear_combination -hd / 2

namespace Data

theorem y_deriv_I_ne_zero (d : Data) (h : d.Admissible) : deriv d.y I ≠ 0 := by
  have hH := (Polynomial.differentiable (d.H.map (algebraMap ℝ ℂ))).differentiableAt.comp I
    (differentiableAt_projection d.ξ d.η I_mem_upper)
  have hr := d.realRoots_differentiable h.η_pos I_mem_upper
  have ht := hasDerivAt_tipRoot d.η I_mem_upper
  have hh := (((hH.hasDerivAt.const_mul (Real.sqrt d.A : ℂ)).mul ht).mul hr.hasDerivAt)
  have hy : HasDerivAt d.y
      ((Real.sqrt d.A : ℂ) * eval d.H (d.z I) * (d.η : ℂ) * d.realRoots I) I := by
    convert hh using 1
    · funext w; rfl
    · simp only [tipRoot_I, Complex.inv_I, neg_sq, Complex.I_sq, mul_zero, zero_mul, zero_add, add_zero, Pi.mul_apply]
      change (Real.sqrt d.A : ℂ) * eval d.H (d.z I) * (d.η : ℂ) * d.realRoots I = _
      simp only [Function.comp_apply]
      change (Real.sqrt d.A : ℂ) * eval d.H (d.z I) * (d.η : ℂ) * d.realRoots I =
        (Real.sqrt d.A : ℂ) * eval d.H (d.z I) * (((d.η/2 : ℝ) : ℂ) * (1 - -1)) * d.realRoots I
      push_cast
      ring
  rw [hy.deriv]
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact mul_ne_zero (by exact_mod_cast ne_of_gt (Real.sqrt_pos.2 h.A_pos)) (by simpa only [z_I] using h.H_tip)
    · exact_mod_cast ne_of_gt h.η_pos
  · exact d.realRoots_ne_zero h.η_pos I_mem_upper

theorem phaseExp_deriv_I_ne_zero (d : Data) (h : d.Admissible) : deriv d.phaseExp I ≠ 0 := by
  have hN := (Polynomial.differentiable (d.N.map (algebraMap ℝ ℂ))).differentiableAt.comp I
    (differentiableAt_projection d.ξ d.η I_mem_upper)
  have hNa : DifferentiableAt ℂ (fun w => eval d.N (d.z w)) I := hN
  have hP := d.piValue_differentiable h.η_pos I_mem_upper
  have hN0 := deriv_I_eq_zero_of_deck_even hNa (fun w hw => by simp only [z_deck])
  have hP0 := deriv_I_eq_zero_of_deck_even hP (fun w hw => piValue_deck d w)
  have hy := d.y_differentiable h.η_pos I_mem_upper
  have hp := d.piValue_ne_zero h.η_pos I_mem_upper
  have hh := (hNa.hasDerivAt.add hy.hasDerivAt).div hP.hasDerivAt hp
  change HasDerivAt d.phaseExp _ I at hh
  rw [hN0, hP0, zero_add, mul_zero, sub_zero] at hh
  rw [hh.deriv]
  exact div_ne_zero (mul_ne_zero (d.y_deriv_I_ne_zero h) hp) (pow_ne_zero _ hp)

/-- The marked logarithm has a simple zero at the branch tip. -/
theorem phase_order_I (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hzero : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) :
    analyticOrderAt Θ I = 1 := by
  have ha := hΘ.analyticAt (upper_open.mem_nhds I_mem_upper)
  apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero
  have he : d.phaseExp =ᶠ[𝓝 I] (fun w => Complex.exp (Θ w)) := by
    filter_upwards [upper_open.mem_nhds I_mem_upper] with w hw
    exact (hexp w hw).symm
  have hh := (hΘ.differentiableAt (upper_open.mem_nhds I_mem_upper)).hasDerivAt.cexp
  have hd := (hh.congr_of_eventuallyEq he).deriv
  simp only [hzero, Complex.exp_zero, one_mul] at hd
  rw [← hd]
  exact d.phaseExp_deriv_I_ne_zero h

#print axioms y_deriv_I_ne_zero
#print axioms phase_order_I

end Data

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

