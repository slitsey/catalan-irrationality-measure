module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

/-- The reflected common phase is holomorphic on either open half plane. -/
theorem phase_differentiableAt {P : Parameters} (C : Curve P) (a : Fin 4)
    {z : ℂ} (hz : z.im ≠ 0) : DifferentiableAt ℂ (phase C a) z := by
  by_cases hu : 0 < z.im
  · have he : phase C a =ᶠ[𝓝 z] C.g a := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hu] with w hw
      simp [phase, hw.le]
    exact (C.g_deriv a z hu).differentiableAt.congr_of_eventuallyEq he
  · have hl : z.im < 0 := lt_of_le_of_ne (le_of_not_gt hu) hz
    have hs : 0 < (star z).im := by simpa using neg_pos.mpr hl
    have hd := (C.g_deriv a (star z) hs).differentiableAt.star_star
    have hds : DifferentiableAt ℂ (fun w => star (C.g a (star w))) z := by
      simpa only [star_star, Function.comp_def] using hd
    have he : phase C a =ᶠ[𝓝 z] (fun w => star (C.g a (star w))) := by
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hl] with w hw
      simp [phase, not_le.mpr hw]
    exact hds.congr_of_eventuallyEq he

theorem phase_analyticAt {P : Parameters} (C : Curve P) (a : Fin 4)
    {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ (phase C a) z := by
  apply DifferentiableOn.analyticAt (s := {w : ℂ | w.im ≠ 0})
    (fun w hw => (phase_differentiableAt C a hw).differentiableWithinAt)
  exact (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz

theorem outer_analyticAt {P : Parameters} (C : Curve P) (j : ℕ)
    {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ (outer C j) z := by
  apply analyticAt_matrix_of_entries
  intro r a
  by_cases hra : r = a
  · subst a
    simp only [outer, Matrix.diagonal_apply_eq]
    exact ((analyticAt_const.mul (phase_analyticAt C r hz)).cexp').mul analyticAt_const
  · simp only [outer, Matrix.diagonal_apply_ne _ hra]
    exact analyticAt_const

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
