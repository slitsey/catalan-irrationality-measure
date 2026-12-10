module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ExtensionGerm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Metric
open CatalanCore.Uniform.Root.G239.Curve.EndsProof

theorem upper_germ_inverse {f : ℂ → ℂ} {x : ℝ} (hf : UpperGerm f x) (hn : f x ≠ 0) :
    UpperGerm (fun z => (f z)⁻¹) x := by
  obtain ⟨F,hF,he⟩ := hf
  have hx : f x=F x := he.self_of_nhds (by simp)
  refine ⟨fun z => (F z)⁻¹,hF.fun_inv (by rwa [← hx]),?_⟩
  filter_upwards [he] with z hz hzi
  rw [hz hzi]

theorem boundary_norm_lower {r : ℂ → ℂ} {x M : ℝ} (hx : HasUpperGerm r x)
    (hb : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ), M ≤ ‖r z‖) : M ≤ ‖boundaryValue r x‖ := by
  letI := upper_real_nhds_neBot x
  exact (isClosed_le continuous_const continuous_norm).mem_of_tendsto (boundaryValue_tendsto hx) hb

theorem upper_extension_inverse_holo_on_disc {r : ℂ → ℂ} {a ρ : ℝ}
    (hr : AnalyticOnNhd ℂ r {z : ℂ | 0 < z.im})
    (hn : ∀ z ∈ ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}, r z ≠ 0) :
    DifferentiableOn ℂ (fun z => (upperExtension r z)⁻¹) (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}) := by
  have hf : DifferentiableOn ℂ (upperExtension r) (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}) :=
    (upper_extension_holo hr).mono (fun z hz => hz.2)
  apply hf.inv
  intro z hz
  rw [upperExtension_upper r hz.2]
  exact hn z hz

#print axioms upper_germ_inverse
#print axioms boundary_norm_lower
#print axioms upper_extension_inverse_holo_on_disc
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked