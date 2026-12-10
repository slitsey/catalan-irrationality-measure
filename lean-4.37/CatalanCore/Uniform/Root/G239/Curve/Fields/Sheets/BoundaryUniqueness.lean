module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLocal

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric

theorem upper_real_nhds_neBot (x : ℝ) : NeBot (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [Complex.closure_setOfPred_lt_im]
  simp only [Complex.ofReal_im, le_refl, mem_setOf_eq]

theorem analytic_upper_germ_unique {F G : ℂ → ℂ} {x : ℝ}
    (hF : AnalyticAt ℂ F (x : ℂ)) (hG : AnalyticAt ℂ G (x : ℂ))
    (he : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → F z = G z) : F =ᶠ[𝓝 (x : ℂ)] G := by
  letI := upper_real_nhds_neBot x
  have hU : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ), F z = G z :=
    eventually_nhdsWithin_iff.mpr he
  have hle : 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ) ≤ 𝓝[≠] (x : ℂ) := by
    apply nhdsWithin_mono
    intro z hz
    exact upper_ne_real hz x
  exact (hF.frequently_eq_iff_eventually_eq hG).mp (hU.frequently.filter_mono hle)

#print axioms analytic_upper_germ_unique

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
