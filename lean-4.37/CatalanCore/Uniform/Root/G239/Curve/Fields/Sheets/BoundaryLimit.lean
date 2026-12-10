module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryExtension

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric

theorem boundaryValue_tendsto {r : ℂ → ℂ} {x : ℝ} (hx : HasUpperGerm r x) :
    Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (boundaryValue r x)) := by
  obtain ⟨F,hF,he⟩ := hx
  rw [boundaryValue_eq hF he]
  apply (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [he] with z hz
  intro hzim
  exact (hz hzim).symm

theorem boundary_weighted_closed {r A : ℂ → ℂ} {x : ℝ} {K : Set ℂ}
    (hx : HasUpperGerm r x) (hA : ContinuousAt A (x : ℂ)) (hK : IsClosed K)
    (he : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ), A z*r z ∈ K) :
    A x*boundaryValue r x ∈ K := by
  letI := upper_real_nhds_neBot x
  exact hK.mem_of_tendsto ((hA.tendsto.mono_left nhdsWithin_le_nhds).mul (boundaryValue_tendsto hx)) he

theorem boundary_profile_limit {r A : ℂ → ℂ} {p : ℝ} {c : ℂ} {S : Set ℝ}
    (hlim : Tendsto (fun z : ℂ => A z*r z) (𝓝[{z : ℂ | 0 < z.im}] (p : ℂ)) (𝓝 c))
    (hgerm : ∀ x ∈ S, HasUpperGerm r x) (hA : ∀ x ∈ S, ContinuousAt A (x : ℂ)) :
    Tendsto (fun x : ℝ => A x*boundaryValue r x) (𝓝[S] p) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.tendsto_nhds.mp hlim (ε/2) (half_pos hε)
  have he' : ∀ᶠ z in 𝓝 (p : ℂ), 0 < z.im → dist (A z*r z) c < ε/2 :=
    eventually_nhdsWithin_iff.mp he
  obtain ⟨U,hUP,hU,hpU⟩ := _root_.eventually_nhds_iff.mp he'
  have hu : ∀ᶠ x : ℝ in 𝓝 p, (x : ℂ) ∈ U :=
    (Complex.continuous_ofReal.tendsto p).eventually (hU.mem_nhds hpU)
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hxU hxS
  have hb : A x*boundaryValue r x ∈ closedBall c (ε/2) := by
    apply boundary_weighted_closed (hgerm x hxS) (hA x hxS) isClosed_closedBall
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (hU.mem_nhds hxU),
      self_mem_nhdsWithin] with z hzU hzUp
    exact (hUP z hzU hzUp).le
  exact lt_of_le_of_lt hb (by linarith)

#print axioms boundary_profile_limit

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

