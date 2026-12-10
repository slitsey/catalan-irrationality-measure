module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.FiniteCluster
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.RootBound
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Metric Polynomial Finset

theorem cluster_zero_of_continuous_equation {α : Type*} {l : Filter α} {b f : α → ℂ} {a y : ℂ}
    {H : ℂ × ℂ → ℂ} (hH : ContinuousAt H (a,y)) (hb : Tendsto b l (𝓝 a))
    (hy : MapClusterPt y l f) (hz : ∀ᶠ t in l, H (b t,f t) = 0) : H (a,y) = 0 := by
  by_contra hn
  have he := hH.eventually (isOpen_ne.mem_nhds hn)
  rw [nhds_prod_eq] at he
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp he
  have hfreq := (mapClusterPt_iff_frequently.mp hy B hB).and_eventually ((hb.eventually hA).and hz)
  obtain ⟨t,htB,htA,ht0⟩ := hfreq.exists
  exact hAB ⟨htA,htB⟩ ht0

/-- A continuous section of a fixed-degree polynomial family has a limit at a finite
boundary point through any convex approach region, even when the limiting root is multiple. -/
theorem polynomial_section_limit {F : ℂ → ℂ[X]} {n : ℕ} {a : ℂ} {U : Set ℂ}
    (hU : Convex ℝ U) (ha : a ∈ closure U) {f : ℂ → ℂ} (hf : ContinuousOn f U)
    (hcoeff : ∀ i < n+1, ContinuousAt (fun z => (F z).coeff i) a)
    (hlead : (F a).coeff n ≠ 0) (hdeg : ∀ᶠ z in 𝓝 a, (F z).natDegree = n)
    (hroot : ∀ᶠ z in 𝓝[U] a, (F z).IsRoot (f z)) :
    ∃ y : ℂ, (F a).IsRoot y ∧ Tendsto f (𝓝[U] a) (𝓝 y) := by
  obtain ⟨A,hA,hbound⟩ := EndsProof.polynomial_roots_locally_bounded hcoeff hlead hdeg
  have hmem : ∀ᶠ z in 𝓝[U] a, f z ∈ closedBall 0 A := by
    filter_upwards [hbound.filter_mono nhdsWithin_le_nhds,hroot] with z hz hr
    exact mem_closedBall_zero_iff.mpr (hz (f z) hr)
  have hFa : F a ≠ 0 := by intro h; simp [h] at hlead
  let S : Set ℂ := (F a).roots.toFinset
  have hS : S.Finite := (F a).roots.toFinset.finite_toSet
  have hcluster : ∀ y ∈ closedBall (0 : ℂ) A, MapClusterPt y (𝓝[U] a) f → y ∈ S := by
    intro y hyK hy
    let H : ℂ × ℂ → ℂ := fun q => ∑ i ∈ range (n+1), (F q.1).coeff i*q.2^i
    have hH : ContinuousAt H (a,y) := by
      unfold H
      apply tendsto_finsetSum
      intro i hi
      have hc : Tendsto (fun q : ℂ × ℂ => (F q.1).coeff i) (𝓝 (a,y)) (𝓝 ((F a).coeff i)) :=
        (hcoeff i (mem_range.mp hi)).tendsto.comp (continuous_fst.tendsto (a,y))
      have hp : Tendsto (fun q : ℂ × ℂ => q.2^i) (𝓝 (a,y)) (𝓝 (y^i)) :=
        (continuous_snd.tendsto (a,y)).pow i
      exact hc.mul hp
    have hz : ∀ᶠ z in 𝓝[U] a, H (z,f z) = 0 := by
      filter_upwards [hdeg.filter_mono nhdsWithin_le_nhds,hroot] with z hd hr
      have he := Polynomial.eval_eq_sum_range' (p := F z) (by omega : (F z).natDegree < n+1) (f z)
      simpa only [H,Polynomial.IsRoot.def,he] using hr
    have hz0 := cluster_zero_of_continuous_equation hH
      (tendsto_id.mono_left nhdsWithin_le_nhds) hy hz
    have hd0 : (F a).natDegree = n := mem_of_mem_nhds hdeg
    have he := Polynomial.eval_eq_sum_range' (p := F a) (by omega : (F a).natDegree < n+1) y
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hFa).mpr
    simpa only [H,← he,Polynomial.IsRoot.def] using hz0
  obtain ⟨y,hy,ht⟩ := exists_limit_of_finite_cluster hU ha hf (isCompact_closedBall 0 A) hmem hS hcluster
  exact ⟨y,(Polynomial.mem_roots hFa).mp (Multiset.mem_toFinset.mp hy),ht⟩
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked


