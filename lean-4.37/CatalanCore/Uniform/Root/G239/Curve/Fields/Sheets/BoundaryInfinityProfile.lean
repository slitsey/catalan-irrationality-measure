module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Bornology

theorem boundary_infinity_profile_limit {r A : ℂ → ℂ} {c : ℂ}
    (hlim : Tendsto (fun z : ℂ => A z*r z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 c))
    (hgerm : ∀ᶠ x : ℝ in cobounded ℝ, HasUpperGerm r x)
    (hA : ∀ x : ℝ, ContinuousAt A (x : ℂ)) :
    Tendsto (fun x : ℝ => A x*boundaryValue r x) (cobounded ℝ) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.tendsto_nhds.mp hlim (ε/2) (half_pos hε)
  have he' : ∀ᶠ z : ℂ in cobounded ℂ, 0 < z.im → dist (A z*r z) c < ε/2 :=
    eventually_inf_principal.mp he
  obtain ⟨R,_,hR⟩ := (Filter.hasBasis_cobounded_norm.eventually_iff).mp he'
  filter_upwards [hgerm,eventually_cobounded_le_norm (R+1)] with x hx hxR
  have hRx : R < ‖(x : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]; simpa only [Real.norm_eq_abs] using lt_of_lt_of_le (by linarith : R < R+1) hxR
  have hopen : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hb : A x*boundaryValue r x ∈ closedBall c (ε/2) := by
    apply boundary_weighted_closed hx (hA x) isClosed_closedBall
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (hopen.mem_nhds hRx),self_mem_nhdsWithin]
      with z hz hzup
    exact (hR hz.le hzup).le
  exact lt_of_le_of_lt hb (by linarith)

#print axioms boundary_infinity_profile_limit

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
