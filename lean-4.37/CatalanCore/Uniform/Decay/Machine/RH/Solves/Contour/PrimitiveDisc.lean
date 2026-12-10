module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.TwoGerms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Neighborhood
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

structure PrimitiveDisc {P : Parameters} (C : Curve P) (I : Fin 9) (x : ℝ) where
  domain : Set ℂ
  centre_mem : (x : ℂ) ∈ domain
  open_set : IsOpen domain
  preconnected : IsPreconnected domain
  symmetric : ∀ z, z ∈ domain ↔ star z ∈ domain
  not_cobounded : domain ∉ cobounded ℂ
  ordinary : domain ⊆ (marked C)ᶜ
  real_interval : ∀ z ∈ domain, z.re ∈ C.interval I
  upperG : Fin 4 → ℂ → ℂ
  lowerG : Fin 4 → ℂ → ℂ
  upper_analytic : ∀ a, AnalyticOnNhd ℂ (upperG a) domain
  lower_analytic : ∀ a, AnalyticOnNhd ℂ (lowerG a) domain
  upper_value : ∀ a, upperG a x = C.g a x
  lower_value : ∀ a, lowerG a x = star (C.g a x)
  reflected_primitives : ∀ a, lowerG a = reflectedScalar (upperG a)
  upper_match : ∀ a z, z ∈ domain → 0 ≤ z.im → upperG a z = phase C a z
  lower_match : ∀ a z, z ∈ domain → z.im < 0 → lowerG a z = phase C a z
  root : ℂ → ℂ
  root_value : root x = Beta.sq x
  root_analytic : AnalyticOnNhd ℂ root domain
  root_ne : ∀ z ∈ domain, root z ≠ 0
  root_match : ∀ z ∈ domain, 0 ≤ z.im → root z = Beta.sq z

theorem interval_isOpen {P : Parameters} (C : Curve P) (I : Fin 9) : IsOpen (C.interval I) := by
  fin_cases I <;> dsimp [Ends.interval]
  all_goals first | exact isOpen_Iio | exact isOpen_Ioi | exact isOpen_Ioo

theorem primitive_disc {P : Parameters} (C : Curve P) {I : Fin 9} {x : ℝ}
    (hx : x ∈ C.interval I) (hxmark : (x : ℂ) ∉ marked C)
    (hm : x ≠ -1) (h0 : x ≠ 0) (h1 : x ≠ 1) : Nonempty (PrimitiveDisc C I x) := by
  classical
  choose G H hG hH hGx hHx heG heH hGH using fun a : Fin 4 => primitive_two_germs C hx hm h0 h1 a
  obtain ⟨q,hq,hqx,hq0,heq⟩ := SimpleEnd.analytic_sq_germ hm h1
  have hmark : IsClosed (marked C) := (by simp [marked] : (marked C).Finite).isClosed
  have he : ∀ᶠ z in 𝓝 (x : ℂ), (z ∉ marked C) ∧ z.re ∈ C.interval I ∧
      AnalyticAt ℂ q z ∧ q z ≠ 0 ∧ (0 ≤ z.im → q z = Beta.sq z) ∧
      ∀ a, AnalyticAt ℂ (G a) z ∧ AnalyticAt ℂ (H a) z ∧
        (0 ≤ z.im → G a z = phase C a z) ∧ (z.im < 0 → H a z = phase C a z) := by
    have ha : ∀ᶠ z in 𝓝 (x : ℂ), ∀ a, AnalyticAt ℂ (G a) z ∧ AnalyticAt ℂ (H a) z ∧
        (0 ≤ z.im → G a z = phase C a z) ∧ (z.im < 0 → H a z = phase C a z) :=
      Filter.eventually_all.mpr (fun a => (hG a).eventually_analyticAt.and
        ((hH a).eventually_analyticAt.and ((heG a).and (heH a))))
    filter_upwards [hmark.isOpen_compl.mem_nhds hxmark,
      ((interval_isOpen C I).preimage Complex.continuous_re).mem_nhds (by simpa using hx),
      hq.eventually_analyticAt,hq.continuousAt.eventually_ne hq0,heq,ha] with z hm hi hq hn he ha
    exact ⟨hm,hi,hq,hn,he,ha⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  let U := Metric.ball (x : ℂ) r
  have hxU : (x : ℂ) ∈ U := Metric.mem_ball_self hr
  have hU : IsOpen U := Metric.isOpen_ball
  have hUi : U ∉ cobounded ℂ := ball_not_cobounded x r
  have hsym (z : ℂ) : z ∈ U ↔ star z ∈ U := by
    have hs : star z-(x : ℂ) = star (z-x) := by simp
    simp only [U,Metric.mem_ball,dist_eq_norm,hs,norm_star]
  exact ⟨{
    domain := U, centre_mem := hxU, open_set := hU, not_cobounded := hUi
    preconnected := (convex_ball (x : ℂ) r).isPreconnected
    symmetric := hsym
    ordinary := fun z hz => (hs hz).1
    real_interval := fun z hz => (hs hz).2.1
    upperG := G, lowerG := H
    upper_analytic := fun a z hz => ((hs hz).2.2.2.2.2 a).1
    lower_analytic := fun a z hz => ((hs hz).2.2.2.2.2 a).2.1
    upper_value := hGx, lower_value := hHx
    reflected_primitives := hGH
    upper_match := fun a z hz => ((hs hz).2.2.2.2.2 a).2.2.1
    lower_match := fun a z hz => ((hs hz).2.2.2.2.2 a).2.2.2
    root := q, root_value := hqx
    root_analytic := fun z hz => (hs hz).2.2.1
    root_ne := fun z hz => (hs hz).2.2.2.1
    root_match := fun z hz => (hs hz).2.2.2.2.1 }⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof



