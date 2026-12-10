module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryExtension
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.UpperGerm
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex

theorem upper_extension_real_value (r : ℂ → ℂ) (x : ℝ) : upperExtension r (x : ℂ)=boundaryValue r x := by
  simp only [upperExtension,Complex.ofReal_im,lt_self_iff_false,ite_false,Complex.ofReal_re]

theorem upper_extension_upper_germ {r : ℂ → ℂ} {x : ℝ} (hx : HasUpperGerm r x) :
    EndsProof.UpperGerm (upperExtension r) x := by
  obtain ⟨F,hF,he⟩ := hx
  exact ⟨F,hF,upperExtension_germ hF he⟩

theorem upper_extension_holo {r : ℂ → ℂ} (hr : AnalyticOnNhd ℂ r {z | 0 < z.im}) :
    DifferentiableOn ℂ (upperExtension r) {z | 0 < z.im} := by
  intro z hz
  have he : upperExtension r =ᶠ[𝓝 z] r := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with u hu
    exact upperExtension_upper r hu
  exact ((hr z hz).differentiableAt.congr_of_eventuallyEq he).differentiableWithinAt

#print axioms upper_extension_upper_germ
#print axioms upper_extension_holo
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
