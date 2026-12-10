module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RankContinuation
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryRealAnalytic
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_reality_constant {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {J : Set ℝ} (hJ : IsPreconnected J)
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0) (hJca : ∀ x ∈ J, x ≠ d.ca)
    (r : ℂ → ℂ) (hr : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hroot : ∀ z, 0 < z.im → d.G (r z) z = 0)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    (boundaryValue r x).im = 0 ↔ (boundaryValue r y).im = 0 := by
  letI : PreconnectedSpace J := Subtype.preconnectedSpace hJ
  have hl : IsLocallyConstant (fun q : J => (boundaryValue r q).im = 0) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro q
    obtain ⟨F,hF,he⟩ := exists_upper_boundary_germ h I (hJI q.property) (hJ0 q q.property) r hr hroot
    have hfr := boundary_germ_quartic d hF he hroot
    have hs := real_interval_separable h I (hJI q.property) (hJ0 q q.property) (hJca q q.property)
    have hFs : d.Gy (F q) q ≠ 0 := by
      have ha : Polynomial.aeval (F q) (d.GPolynomial q) = 0 := by
        simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.G] using hfr.self_of_nhds
      simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.Gy] using hs.aeval_derivative_ne_zero ha
    have hstable := real_root_germ_reality_stable d hF.continuousAt hfr hFs
    have hBeq := boundaryValue_real_germ hF he
    have hres : ∀ᶠ t : ℝ in 𝓝 (q : ℝ), ((boundaryValue r t).im = 0) = ((boundaryValue r q).im = 0) := by
      filter_upwards [hstable,hBeq] with t ht hBt
      apply propext
      simpa only [hBt,boundaryValue_eq hF he] using ht
    have hresJ := hres.filter_mono (nhdsWithin_le_nhds : 𝓝[J] (q : ℝ) ≤ 𝓝 (q : ℝ))
    rw [nhdsWithin_eq_map_subtypeVal q.property] at hresJ
    simpa only [Filter.eventually_map] using hresJ
  exact Iff.of_eq (hl.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩)

theorem boundary_real_root_rank_constant {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {J : Set ℝ} (hJ : Convex ℝ J)
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0) (hJca : ∀ x ∈ J, x ≠ d.ca)
    (r : ℂ → ℂ) (hr : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hroot : ∀ z, 0 < z.im → d.G (r z) z = 0)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxreal : (boundaryValue r x).im = 0) :
    realRootRank d x (boundaryValue r x).re = realRootRank d y (boundaryValue r y).re := by
  have hreal (t : ℝ) (ht : t ∈ J) : (boundaryValue r t).im = 0 :=
    (boundary_reality_constant h I hJ.isPreconnected hJI hJ0 hJca r hr hroot hx ht).mp hxreal
  have hc : ContinuousOn (fun t : ℝ => (boundaryValue r t).re) J := by
    intro t ht
    obtain ⟨F,hF,he⟩ := exists_upper_boundary_germ h I (hJI ht) (hJ0 t ht) r hr hroot
    exact (Complex.continuous_re.continuousAt.comp (boundaryValue_real_analytic hF he).continuousAt).continuousWithinAt
  have hrr (t : ℝ) (ht : t ∈ J) : d.G ((boundaryValue r t).re : ℝ) t = 0 := by
    have he : (((boundaryValue r t).re : ℝ) : ℂ) = boundaryValue r t := by
      apply Complex.ext <;> simp [hreal t ht]
    rw [he]
    exact boundaryValue_quartic h I (hJI ht) (hJ0 t ht) r hr hroot
  exact real_root_rank_constant h I hJ hJI hJ0 hJca _ hc hrr hx hy
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
