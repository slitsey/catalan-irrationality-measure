module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.PolynomialSections

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Polynomial

theorem analytic_finite_selection {ι : Type*} [Finite ι] {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hne : U.Nonempty)
    {r : ℂ → ℂ} {f : ι → ℂ → ℂ} (hr : AnalyticOnNhd ℂ r U)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) (he : ∀ z ∈ U, ∃ i, r z=f i z) :
    ∃ i, EqOn r (f i) U := by
  obtain ⟨z,hz⟩ := hne
  have he' : ∀ᶠ t in 𝓝[≠] z, ∃ i, r t=f i t := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (hU.mem_nhds hz)] with t ht
    exact he t ht
  obtain ⟨i,hi⟩ := Filter.frequently_exists.mp he'.frequently
  exact ⟨i,hr.eqOn_of_preconnected_of_frequently_eq (hf i) hconn hz hi⟩

theorem analytic_lower_section_germ {r : ℂ → ℂ} {f : Fin 4 → ℂ → ℂ}
    (hr : AnalyticOnNhd ℂ r {u : ℂ | u.im < 0})
    (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (he : ∀ᶠ u in 𝓝 (0 : ℂ), u.im < 0 → ∃ i, r u=f i u) :
    ∃ i, ∀ᶠ u in 𝓝 (0 : ℂ), u.im < 0 → r u=f i u := by
  have han : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ i, AnalyticAt ℂ (f i) u :=
    eventually_all.mpr (fun i => (hf i).eventually_analyticAt)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.mp (han.and he)
  let U := Metric.ball (0 : ℂ) ε ∩ {u : ℂ | u.im < 0}
  have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
  have hconn : IsPreconnected U :=
    ((convex_ball (0 : ℂ) ε).inter (convex_halfSpace_im_lt 0)).isPreconnected
  haveI : NeBot (𝓝[{u : ℂ | u.im < 0}] (0 : ℂ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [Complex.closure_setOfPred_im_lt]
    simp
  have hne : U.Nonempty := by
    have hb : ∀ᶠ u in 𝓝[{u : ℂ | u.im < 0}] (0 : ℂ), u ∈ Metric.ball (0 : ℂ) ε :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hε)
    obtain ⟨u,huB,huL⟩ := (hb.and self_mem_nhdsWithin).exists
    exact ⟨u,huB,huL⟩
  obtain ⟨i,hi⟩ := analytic_finite_selection hU hconn hne (hr.mono inter_subset_right)
    (fun i u hu => (hball u hu.1).1 i)
    (fun u hu => (hball u hu.1).2 hu.2)
  refine ⟨i,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with u hu
  intro huL
  exact hi ⟨hu,huL⟩

#print axioms analytic_lower_section_germ

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
