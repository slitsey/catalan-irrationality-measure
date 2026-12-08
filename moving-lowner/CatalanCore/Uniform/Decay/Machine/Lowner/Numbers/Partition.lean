module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.PartitionGeometry

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : Numbers D)

noncomputable def gapTerm (x : ℝ) (iv : ℝ × ℝ) : ℝ := by
  classical
  exact if x∈Ioo iv.1 iv.2 then n.gapWeight iv else 0
noncomputable def bandTerm (x : ℝ) (iv : ℝ × ℝ) : ℝ := by
  classical
  exact if x∈Ioo iv.1 iv.2 then 1+2*nodeDensity n.data.e iv.1-n.physicalPhase x else 0

noncomputable def gapDensitySum (x : ℝ) : ℝ := by
  classical
  exact (n.gaps.map fun B => if x∈Ioo B.lo B.hi then B.w else 0).sum
noncomputable def bandDensitySum (x : ℝ) : ℝ := by
  classical
  exact (n.bands.map fun B => if x∈Ioo B.lo B.hi then B.base-n.physicalPhase x else 0).sum

 theorem gapDensitySum_eq (x : ℝ) : n.gapDensitySum x=(n.gapPairs.map (n.gapTerm x)).sum := by
  simp only [gapDensitySum,gaps,List.map_map,Function.comp_def,gapTerm]
  congr 1
 theorem bandDensitySum_eq (x : ℝ) : n.bandDensitySum x=(n.intervals.map (n.bandTerm x)).sum := by
  simp only [bandDensitySum,bands,List.map_map,Function.comp_def,bandTerm]
  congr 1

 theorem bandTerm_density {iv : ℝ × ℝ} (hi : iv∈n.intervals) {x : ℝ} (hx : x∈Ioo iv.1 iv.2) :
    n.bandTerm x iv= prospectiveDensity n.data n.toNumbersAlgebra.phase n.J x+nodeDensity n.data.e x := by
  classical
  have hxc : x∈Icc iv.1 iv.2 := ⟨hx.1.le,hx.2.le⟩
  have hu := n.toNumbersAlgebra.certificate.closed_uncharged n.admissible n.endpoints_uncharged hi hxc
  rw [bandTerm,if_pos hx,n.physicalPhase_on_band hi hxc,prospectiveDensity_eq _ _ _ hu]
  unfold rawDensity
  rw [n.toNumbersAlgebra.certificate.nodeDensity_constant n.admissible n.endpoints_uncharged hi hxc,
    sideFactor_on_band (n.toNumbersAlgebra.J_outside iv hi) hx]
  ring

/-- Off the algebraic cuts, finite adjacency and separated occupied bands
cover each point between any two cuts exactly once. -/
theorem density_partition_between_cuts {x l r : ℝ}
    (hl : l∈densityCuts n.data n.J) (hr : r∈densityCuts n.data n.J)
    (hlx : l< x) (hxr : x< r) (hx : x∉densityCuts n.data n.J) :
    n.gapDensitySum x+n.bandDensitySum x=
      prospectiveDensity n.data n.toNumbersAlgebra.phase n.J x+nodeDensity n.data.e x := by
  classical
  rw [n.gapDensitySum_eq,n.bandDensitySum_eq]
  by_cases hband : ∃ iv∈n.intervals, x∈Ioo iv.1 iv.2
  · obtain ⟨iv,hi,hxi⟩ := hband
    have hg : (n.gapPairs.map (n.gapTerm x)).sum=0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨jv,hj,rfl⟩ := List.mem_map.mp hv
      unfold gapTerm
      apply if_neg
      intro hxj
      exact n.gap_band_disjoint hj hi hxj hxi
    have hb : (n.intervals.map (n.bandTerm x)).sum= n.bandTerm x iv := by
      apply NumbersAux.sum_unique n.intervals (n.bandTerm x) iv n.intervals_nodup hi
      intro jv hj hne
      unfold bandTerm
      apply if_neg
      intro hxj
      exact hne (n.interval_hit_unique hj hi hxj hxi)
    rw [hg,hb,zero_add]
    exact n.bandTerm_density hi hxi
  · have hout : ∀ iv∈n.intervals, x∉Ioo iv.1 iv.2 := by
      intro iv hi hxi
      exact hband ⟨iv,hi,hxi⟩
    obtain ⟨iv,hi,hxi⟩ := n.exists_gap_hit hl hr hlx hxr hx hout
    have hg : (n.gapPairs.map (n.gapTerm x)).sum= n.gapTerm x iv := by
      apply NumbersAux.sum_unique n.gapPairs (n.gapTerm x) iv n.gapPairs_nodup hi
      intro jv hj hne
      unfold gapTerm
      apply if_neg
      intro hxj
      exact hne (n.gap_hit_unique hj hi hxj hxi)
    have hb : (n.intervals.map (n.bandTerm x)).sum=0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨jv,hj,rfl⟩ := List.mem_map.mp hv
      exact if_neg (hout jv hj)
    rw [hg,hb,add_zero,gapTerm,if_pos hxi]
    exact (n.gap_density_constant hi hxi).symm

/-- C26 in the literal lists consumed by the particle-density adapter. It
covers the common-node probe and the suffix, with no whole-interval premise. -/
theorem density_partition {x : ℝ} (hx : x∈Ioo (0 : ℝ) 1 ∨ x∈Ioo (1 : ℝ) n.data.e)
    (hcut : x∉densityCuts n.data n.J) :
    (n.gaps.map fun B => if x∈Ioo B.lo B.hi then B.w else 0).sum+
      (n.bands.map fun B => if x∈Ioo B.lo B.hi then B.base-n.physicalPhase x else 0).sum=
      prospectiveDensity n.data n.toNumbersAlgebra.phase n.J x+nodeDensity n.data.e x := by
  change n.gapDensitySum x+n.bandDensitySum x=_
  rcases hx with hx | hx
  · exact n.density_partition_between_cuts (by simp [densityCuts]) (by simp [densityCuts]) hx.1 hx.2 hcut
  · exact n.density_partition_between_cuts (by simp [densityCuts]) (by simp [densityCuts]) hx.1 hx.2 hcut

#print axioms density_partition_between_cuts
#print axioms density_partition
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
