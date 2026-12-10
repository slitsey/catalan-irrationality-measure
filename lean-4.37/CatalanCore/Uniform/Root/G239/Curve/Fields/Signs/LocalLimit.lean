module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.BoundaryLimit

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Metric

 theorem real_bound_of_upperAt {f : ℂ → ℂ} {J : Set ℝ} {c : ℝ} {a : ℂ}
    (hc : ∀ x ∈ J, ContinuousWithinAt f {z : ℂ | 0 ≤ z.im} (x : ℂ))
    (ht : Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (c : ℂ)) (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x ∈ J, dist x c < r → ‖f x-a‖ ≤ ε := by
  have he : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (c : ℂ), ‖f z-a‖ < ε := by
    simpa only [Metric.mem_ball,dist_eq_norm] using ht.eventually (Metric.ball_mem_nhds a hε)
  change ∀ᶠ z : ℂ in (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | 0 < z.im}), ‖f z-a‖ < ε at he
  rw [eventually_inf_principal] at he
  obtain ⟨r,hr,hbase⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r,hr,?_⟩
  intro x hx hxr
  haveI := upperReal_neBot x
  have ht' : Tendsto (fun z : ℂ => ‖f z-a‖) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 ‖f x-a‖) :=
    ((hc x hx).sub (continuousWithinAt_const (b := a))).norm.mono_left
      (nhdsWithin_mono _ (fun z hz => show 0 ≤ z.im from (show 0 < z.im from hz).le))
  have hxr' : dist (x : ℂ) (c : ℂ) < r := by simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hxr
  have hn : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), dist z (c : ℂ) < r :=
    (continuous_id.dist continuous_const).continuousAt.eventually
      (isOpen_Iio.eventually_mem hxr')
  apply le_of_tendsto ht'
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hi
  exact (hbase hz hi).le

#print axioms real_bound_of_upperAt
end CatalanCore.Uniform.Root.G239.Curve
