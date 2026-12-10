module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Continue
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Interval
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

abbrev HalfPlane := {z : ℂ // 0 < z.im}

noncomputable def liftHalfPlane {W : ℂ → ℂ} (s : Seed W) (t : ℝ) : HalfPlane :=
  ⟨(maximalLift s t).val, (maximalLift s t).property.1⟩

/-- A finite maximal endpoint has no cluster point in the open half-plane. -/
theorem no_interior_cluster
    {W : ℂ → ℂ} (hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    (s : Seed W) (hb : BddAbove (reach s)) (z : HalfPlane) :
    ¬ MapClusterPt z (𝓝[reach s] (sSup (reach s))) (liftHalfPlane s) := by
  intro hcl
  let B := sSup (reach s)
  let l := 𝓝[reach s] B
  have hW : ∀ q ∈ PositiveLocus W, AnalyticAt ℂ W q := fun q hq => hhol q hq.1
  have hlevel : (fun t => W (liftHalfPlane s t).val) =ᶠ[l]
      (fun t : ℝ => (t : ℂ) * Complex.I) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact maximalLift_level hW hreg ht
  have hlim : Tendsto (fun t => W (liftHalfPlane s t).val) l (𝓝 ((B : ℂ) * Complex.I)) := by
    have hc : Continuous (fun t : ℝ => (t : ℂ) * Complex.I) := by fun_prop
    exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hlevel.symm
  have hcW : ContinuousAt (fun q : HalfPlane => W q.val) z :=
    (hhol z.val z.property).continuousAt.comp continuousAt_subtypeVal
  have hwz : W z.val = (B : ℂ) * Complex.I :=
    eq_of_nhds_neBot ((hcl.continuousAt_comp hcW).clusterPt.mono hlim)
  have hzpos : z.val ∈ PositiveLocus W := by
    refine ⟨z.property, ?_, ?_⟩
    · rw [hwz]; simp
    · rw [hwz]; simpa using reach_sup_pos s hb
  let q : Locus W := ⟨z.val, hzpos⟩
  obtain ⟨a, ha, U, hU, havoid⟩ := maximalLift_avoids_regular hW hreg s
    (fun t ht => le_csSup hb ht) (z := q) hwz
  have hfreq : ∃ᶠ t in l, (liftHalfPlane s t).val ∈ U :=
    mapClusterPt_iff_frequently.mp hcl (Subtype.val ⁻¹' U)
      (continuousAt_subtypeVal.eventually hU)
  have hevent : ∀ᶠ t in l, (liftHalfPlane s t).val ∉ U := by
    have hgt : ∀ᶠ t in l, a < t :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ha)
    filter_upwards [self_mem_nhdsWithin, hgt] with t ht hat
    exact havoid t ht hat
  obtain ⟨t, hin, hout⟩ := (hfreq.and_eventually hevent).exists
  exact hout hin

/-- The finite maximal lift leaves every compact subset of the half-plane. -/
theorem maximalLift_escapes_finite
    {W : ℂ → ℂ} (hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    (s : Seed W) (hb : BddAbove (reach s)) :
    Tendsto (liftHalfPlane s) (𝓝[reach s] (sSup (reach s))) (cocompact HalfPlane) := by
  apply Filter.hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  by_contra h
  have hf : ∃ᶠ t in 𝓝[reach s] (sSup (reach s)), liftHalfPlane s t ∈ K := by
    simpa only [Filter.Frequently, not_not, mem_compl_iff] using h
  obtain ⟨z, hz, hcl⟩ := hK.exists_mapClusterPt_of_frequently hf
  exact no_interior_cluster hhol hreg s hb z hcl

/-- An unbounded parameter lift also leaves every compact set, since Im W=t. -/
theorem maximalLift_escapes_infinite
    {W : ℂ → ℂ} (hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    (s : Seed W) (hb : ¬ BddAbove (reach s)) :
    Tendsto (liftHalfPlane s) atTop (cocompact HalfPlane) := by
  have hW : ∀ q ∈ PositiveLocus W, AnalyticAt ℂ W q := fun q hq => hhol q hq.1
  have hc : Continuous (fun q : HalfPlane => (W q.val).im) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact Complex.continuous_im.continuousAt.comp
      ((hhol q.val q.property).continuousAt.comp continuousAt_subtypeVal)
  apply Filter.hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  obtain ⟨R, hR⟩ := (hK.image hc).bddAbove
  filter_upwards [eventually_gt_atTop (max 0 R)] with t ht
  intro hin
  have ht0 : 0 < t := (le_max_left 0 R).trans_lt ht
  have htr : t ∈ reach s := by rw [reach_eq_Ioi s hb]; exact ht0
  have hl : (W (liftHalfPlane s t).val).im = t := by
    simpa [liftHalfPlane] using congrArg Complex.im (maximalLift_level hW hreg htr)
  have hle : (W (liftHalfPlane s t).val).im ≤ R := hR ⟨liftHalfPlane s t, hin, rfl⟩
  rw [hl] at hle
  exact (not_lt_of_ge hle) ((le_max_right 0 R).trans_lt ht)

#print axioms maximalLift_escapes_finite
#print axioms maximalLift_escapes_infinite

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc


