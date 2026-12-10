module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.PolynomialLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.GermUniqueness
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem upper_simple_cluster_limit {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {a : ℝ} (r : ℂ → ℂ)
    (hra : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hrq : ∀ z, 0 < z.im → d.G (r z) z=0) {c : ℂ}
    (hc : MapClusterPt c (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) r)
    (hs : d.Gy c a ≠ 0) : Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c) := by
  have hroot : d.G c a=0 := by
    apply cluster_zero_of_continuous_equation (quartic_analytic d ((a : ℂ),c)).continuousAt
      (tendsto_id.mono_left nhdsWithin_le_nhds) hc
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hrq z hz
  obtain ⟨F,hFa,hFc,hFq,hFu⟩ := quartic_local_root d hroot hs
  have hn : ∀ᶠ z in 𝓝 (a : ℂ), AnalyticAt ℂ F z ∧ d.G (F z) z=0 ∧ z ≠ d.w := by
    filter_upwards [hFa.eventually_analyticAt,hFq,eventually_ne_nhds (upper_ne_real h.w_im a).symm] with z hz hq hw
    exact ⟨hz,hq,hw⟩
  obtain ⟨δ,hδ,hδall⟩ := Metric.eventually_nhds_iff_ball.mp hn
  rw [nhds_prod_eq] at hFu
  obtain ⟨V,hV,W,hW,hVW⟩ := Filter.mem_prod_iff.mp hFu
  have hbase : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), z ∈ V ∧ z ∈ ball (a : ℂ) δ ∧ 0 < z.im := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hV,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a : ℂ) hδ),self_mem_nhdsWithin] with z hzV hzB hzU
    exact ⟨hzV,hzB,hzU⟩
  obtain ⟨z,hzW,hzV,hzB,hzU⟩ := ((mapClusterPt_iff_frequently.mp hc W hW).and_eventually hbase).exists
  have hu : d.G (r z) z=0 ↔ F z=r z := hVW (show (z,r z) ∈ V ×ˢ W from ⟨hzV,hzW⟩)
  have heq : r z=F z := (hu.mp (hrq z hzU)).symm
  have hD : IsOpen (ball (a : ℂ) δ ∩ {z : ℂ | 0 < z.im}) := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hconn : IsPreconnected (ball (a : ℂ) δ ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_ball (a : ℂ) δ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hsame := analytic_roots_eqOn d hD hconn (fun t ht => hra t ht.2)
    (fun t ht => (hδall t ht.1).1) (fun t ht => hrq t ht.2)
    (fun t ht => (hδall t ht.1).2.1) (show z ∈ ball (a : ℂ) δ ∩ {z : ℂ | 0 < z.im} from ⟨hzB,hzU⟩)
    heq (upper_simple h hzU (hδall z hzB).2.2 (hrq z hzU))
  have he : ∀ᶠ t in 𝓝 (a : ℂ), 0 < t.im → r t=F t := by
    filter_upwards [ball_mem_nhds (a : ℂ) hδ] with t ht hti
    exact hsame ⟨ht,hti⟩
  have ht := boundaryValue_tendsto (r := r) (x := a) ⟨F,hFa,he⟩
  simpa only [boundaryValue_eq hFa he,hFc] using ht

#print axioms upper_simple_cluster_limit
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked