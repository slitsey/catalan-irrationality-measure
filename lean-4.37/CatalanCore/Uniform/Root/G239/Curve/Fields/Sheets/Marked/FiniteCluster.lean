module
public import Mathlib
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Metric

/-- A continuous function on a convex approach region, bounded in a compact set,
has a limit when its possible cluster values form a finite set. -/
theorem exists_limit_of_finite_cluster {U : Set ℂ} (hU : Convex ℝ U) {a : ℂ}
    (ha : a ∈ closure U) {f : ℂ → ℂ} (hf : ContinuousOn f U) {K S : Set ℂ}
    (hK : IsCompact K) (hmem : ∀ᶠ z in 𝓝[U] a, f z ∈ K) (hS : S.Finite)
    (hcluster : ∀ y ∈ K, MapClusterPt y (𝓝[U] a) f → y ∈ S) :
    ∃ y ∈ S, Tendsto f (𝓝[U] a) (𝓝 y) := by
  haveI : NeBot (𝓝[U] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  obtain ⟨y,hyK,hy⟩ := hK.exists_mapClusterPt (tendsto_principal.mpr hmem)
  have hyS := hcluster y hyK hy
  have htS := hK.tendsto_nhdsSet_of_mapClusterPt hmem hcluster
  refine ⟨y,hyS,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨ρ,hρ,havoid⟩ := (Set.Ioo_infinite hε).exists_notMem_finite (hS.image (fun w => dist w y))
  have hne : ∀ w ∈ S, dist w y ≠ ρ := by
    intro w hw he
    exact havoid ⟨w,hw,he⟩
  have hV : IsOpen {w : ℂ | dist w y ≠ ρ} := isOpen_ne_fun (continuous_id.dist continuous_const) continuous_const
  have hev : ∀ᶠ z in 𝓝[U] a, dist (f z) y ≠ ρ :=
    htS.eventually (hV.mem_nhdsSet.mpr hne)
  obtain ⟨N,hN,hNU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨δ,hδ,hδN⟩ := Metric.mem_nhds_iff.mp hN
  let D : Set ℂ := ball a δ ∩ U
  have hDm : D ∈ 𝓝[U] a := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hδ)) self_mem_nhdsWithin
  have hnear : ∃ᶠ z in 𝓝[U] a, f z ∈ ball y ρ :=
    mapClusterPt_iff_frequently.mp hy _ (ball_mem_nhds y hρ.1)
  obtain ⟨z,hzclose,hzD⟩ := (hnear.and_eventually hDm).exists
  have hpre : IsPreconnected D := ((convex_ball a δ).inter hU).isPreconnected
  have hdist : ContinuousOn (fun z => dist (f z) y) D := by
    intro z hz
    simpa only [D,dist_eq_norm,Pi.sub_apply] using ((hf z hz.2).mono inter_subset_right |>.sub continuousWithinAt_const).norm
  have hnot : ∀ z ∈ D, dist (f z) y ≠ ρ := fun z hz => hNU ⟨hδN hz.1,hz.2⟩
  have hsmall : ∀ z ∈ D, dist (f z) y < ρ := fun v hv => hpre.gt_of_ne hdist hnot ⟨z,hzD,hzclose⟩ hv
  filter_upwards [hDm] with z hz
  exact (hsmall z hz).trans hρ.2
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked


