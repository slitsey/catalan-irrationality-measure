module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Matrix
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- The reflected exterior phase has the same logarithmic asymptotic in both half planes. -/
theorem phase_three_infty {P : Parameters} (C : Curve P) :
    Tendsto (fun z : ℂ => (phase C 3 z).re + Real.log ‖z‖)
      (cobounded ℂ) (𝓝 (C.l 3)) := by
  let fold : ℂ → ℂ := fun z => ⟨z.re, |z.im|⟩
  have heq (z : ℂ) : (phase C 3 z).re = (C.g 3 (fold z)).re := by
    by_cases hz : 0 ≤ z.im
    · have he : fold z = z := by apply Complex.ext <;> simp [fold, abs_of_nonneg hz]
      simp [phase, hz, he]
    · have he : fold z = star z := by apply Complex.ext <;> simp [fold, abs_of_neg (lt_of_not_ge hz)]
      simp [phase, hz, he]
  have hn (z : ℂ) : ‖fold z‖ = ‖z‖ := by
    by_cases hz : 0 ≤ z.im
    · congr 1; apply Complex.ext <;> simp [fold, abs_of_nonneg hz]
    · have he : fold z = star z := by apply Complex.ext <;> simp [fold, abs_of_neg (lt_of_not_ge hz)]
      rw [he, norm_star]
  have hfold : Tendsto fold (cobounded ℂ) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
    apply tendsto_inf.mpr
    constructor
    · rw [← tendsto_norm_atTop_iff_cobounded]
      simpa only [Function.comp_def, hn] using (tendsto_norm_cobounded_atTop : Tendsto (norm : ℂ → ℝ) (cobounded ℂ) atTop)
    · exact tendsto_principal.mpr (Eventually.of_forall (fun z => abs_nonneg z.im))
  have hh := Complex.continuous_re.continuousAt.tendsto.comp ((C.g_infty 3).comp hfold)
  simpa [Function.comp_def, Complex.sub_re, Complex.add_re, Complex.log_re, heq, hn] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof
