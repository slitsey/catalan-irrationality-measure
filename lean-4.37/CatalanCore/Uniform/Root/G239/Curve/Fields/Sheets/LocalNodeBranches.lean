module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.RootExhaustion

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Polynomial CatalanMeasure.Parametric

theorem ordinary_node_branches_at {P : Parameters} (d : AlgebraicData P) {z y : ℂ}
    (hG : d.G y z = 0) (hGy : d.Gy y z = 0) (hGt : d.Gt y z = 0)
    (hyy : d.Gyy y z ≠ 0) (hH : d.Gyy y z*d.Gtt y z-(d.Gyt y z)^2 ≠ 0) :
    ∃ f g : ℂ → ℂ, AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧ f z = y ∧ g z = y ∧
      deriv f z ≠ deriv g z ∧ ∀ᶠ t in 𝓝 z, d.G (f t) t = 0 ∧ d.G (g t) t = 0 := by
  obtain ⟨f,g,hfa,hga,hf0,hg0,hd,hroot⟩ := ordinary_node_branches d hG hGy hGt hyy hH
  have shift_deriv (v : ℂ → ℂ) (hv : AnalyticAt ℂ v 0) :
      deriv (fun t => v (t-z)) z = deriv v 0 := by
    have hh := hv.differentiableAt.hasDerivAt.comp_of_eq z ((hasDerivAt_id z).sub_const z) (sub_self z).symm
    simpa only [mul_one, Function.comp_def, id_eq] using hh.deriv
  refine ⟨fun t => f (t-z),fun t => g (t-z),?_,?_,?_,?_,?_,?_⟩
  · simpa only [zero_add] using hfa.comp_sub z
  · simpa only [zero_add] using hga.comp_sub z
  · simpa only [sub_self] using hf0
  · simpa only [sub_self] using hg0
  · simpa only [shift_deriv f hfa,shift_deriv g hga] using hd
  · have ht : Tendsto (fun t : ℂ => t-z) (𝓝 z) (𝓝 0) := by
      simpa only [sub_self, id_eq] using (tendsto_id : Tendsto (fun t : ℂ => t) (𝓝 z) (𝓝 z)).sub_const z
    filter_upwards [ht.eventually hroot] with t htr
    have he : z+(t-z)=t := by ring
    simpa only [he] using htr

#print axioms ordinary_node_branches_at

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

