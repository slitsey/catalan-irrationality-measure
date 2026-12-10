module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Metric Bornology

theorem boundary_profile_cobounded {r A : ℂ → ℂ} {c : ℂ} {S : Set ℝ}
    (hlim : Tendsto (fun z : ℂ => A z*r z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 c))
    (hgerm : ∀ x ∈ S, HasUpperGerm r x) (hA : ∀ x ∈ S, ContinuousAt A (x : ℂ)) :
    Tendsto (fun x : ℝ => A x*boundaryValue r x) (cobounded ℝ ⊓ 𝓟 S) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.tendsto_nhds.mp hlim (ε/2) (half_pos hε)
  have he' : ∀ᶠ z in cobounded ℂ, 0 < z.im → dist (A z*r z) c < ε/2 :=
    eventually_inf_principal.mp he
  obtain ⟨R,_,hR⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp he'
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_cobounded_le_norm (E := ℝ) (R+1)] with x hx
  intro hxS
  have hxR : R < ‖(x : ℂ)‖ := by
    have hxn : ‖(x : ℂ)‖=‖x‖ := by simp
    rw [hxn]; linarith
  have hb : A x*boundaryValue r x ∈ closedBall c (ε/2) := by
    apply boundary_weighted_closed (hgerm x hxS) (hA x hxS) isClosed_closedBall
    have hn : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), R < ‖z‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hxR
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzUp
    exact (hR hz.le hzUp).le
  exact lt_of_le_of_lt hb (by linarith)

#print axioms boundary_profile_cobounded
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
