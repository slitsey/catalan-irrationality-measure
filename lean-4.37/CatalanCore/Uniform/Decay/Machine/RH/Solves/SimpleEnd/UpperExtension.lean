module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Analytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Uniqueness

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric

theorem upper_germ_unique {f g d : ℂ → ℂ} {e : ℝ}
    (hf : ContinuousWithinAt f {z : ℂ | 0 ≤ z.im} (e : ℂ))
    (hg : ContinuousWithinAt g {z : ℂ | 0 ≤ z.im} (e : ℂ)) (h0 : f e = g e)
    (hd : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → HasDerivAt f (d z) z ∧ HasDerivAt g (d z) z) :
    ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → f z = g z := by
  obtain ⟨r, hr, hrd⟩ := Metric.mem_nhds_iff.mp hd
  let S := ball (e : ℂ) r ∩ {z : ℂ | 0 < z.im}
  have hS : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hc : IsPreconnected S :=
    ((convex_ball (e : ℂ) r).inter (convex_halfSpace_im_gt (0 : ℝ))).isPreconnected
  have hecl : (e : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have he : (e : ℂ) ∈ closure S := isOpen_ball.inter_closure ⟨mem_ball_self hr, hecl⟩
  have hsub : S ⊆ {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    change z ∈ ball (e : ℂ) r ∧ 0 < z.im at hz
    change 0 ≤ z.im
    exact hz.2.le
  have hfd (z : ℂ) (hz : z ∈ S) := (hrd hz.1 hz.2).1
  have hgd (z : ℂ) (hz : z ∈ S) := (hrd hz.1 hz.2).2
  have heq := eqOn_of_deriv_eq_at_boundary hS hc he
    (fun z hz => (hfd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hfd z hz).deriv.trans (hgd z hz).deriv.symm)
    (hf.mono hsub) (hg.mono hsub) h0
  filter_upwards [ball_mem_nhds (e : ℂ) hr] with z hz
  intro him
  exact heq ⟨hz, him⟩

theorem analytic_extension_upper {g r : ℂ → ℂ} {e : ℝ}
    (hg : ContinuousWithinAt g {z : ℂ | 0 ≤ z.im} (e : ℂ))
    (hr : AnalyticAt ℂ r (e : ℂ))
    (hd : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → HasDerivAt g (r z) z) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G e ∧ G e = g e ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → g z = G z := by
  obtain ⟨G, hG, hGe, hGd⟩ := analytic_primitive_germ hr (g e)
  refine ⟨G, hG, hGe, upper_germ_unique (d := r) hg hG.continuousAt.continuousWithinAt hGe.symm ?_⟩
  filter_upwards [hd, hGd] with z hz hGz
  intro him
  exact ⟨hz him, hGz⟩

theorem upper_extension_closed {g G : ℂ → ℂ} {e : ℝ}
    (hg : ContinuousOn g {z : ℂ | 0 ≤ z.im}) (hG : AnalyticAt ℂ G (e : ℂ))
    (heq : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → g z = G z) :
    ∀ᶠ z in 𝓝 (e : ℂ), 0 ≤ z.im → g z = G z := by
  have hn := hG.eventually_analyticAt.and heq
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hn
  let S := ball (e : ℂ) r ∩ {z : ℂ | 0 < z.im}
  have hSsub : S ⊆ {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    change z ∈ ball (e : ℂ) r ∧ 0 < z.im at hz
    change 0 ≤ z.im
    exact hz.2.le
  have hsEq : S.EqOn g G := fun z hz => (hsub hz.1).2 hz.2
  filter_upwards [ball_mem_nhds (e : ℂ) hr] with z hz
  intro him
  have hzcl : z ∈ closure S := by
    apply isOpen_ball.inter_closure
    refine ⟨hz, ?_⟩
    rw [Complex.closure_setOfPred_lt_im]
    exact him
  haveI : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hzcl
  have hfg : g =ᶠ[𝓝[S] z] G := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hsEq hy
  have hgt : Tendsto g (𝓝[S] z) (𝓝 (g z)) := ((hg z him).mono hSsub).tendsto
  have hGt : Tendsto G (𝓝[S] z) (𝓝 (G z)) :=
    (hsub hz).1.continuousAt.continuousWithinAt.tendsto
  exact tendsto_nhds_unique hgt (hGt.congr' hfg.symm)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
