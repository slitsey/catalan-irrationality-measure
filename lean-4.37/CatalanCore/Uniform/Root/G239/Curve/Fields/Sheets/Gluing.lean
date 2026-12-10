module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.GermUniqueness

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set

theorem exists_analytic_glue {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g V)
    (hfg : EqOn f g (U ∩ V)) :
    ∃ r : ℂ → ℂ, AnalyticOnNhd ℂ r (U ∪ V) ∧ EqOn r f U ∧ EqOn r g V := by
  classical
  let r : ℂ → ℂ := fun z => if z ∈ U then f z else g z
  have heU : EqOn r f U := by intro z hz; exact if_pos hz
  have heV : EqOn r g V := by
    intro z hz
    dsimp only [r]
    split_ifs with hu
    · exact hfg ⟨hu,hz⟩
    · rfl
  refine ⟨r,?_,heU,heV⟩
  intro z hz
  rcases hz with hu|hv
  · apply (hf z hu).congr
    filter_upwards [hU.mem_nhds hu] with t ht
    exact (heU ht).symm
  · apply (hg z hv).congr
    filter_upwards [hV.mem_nhds hv] with t ht
    exact (heV ht).symm

#print axioms exists_analytic_glue

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
