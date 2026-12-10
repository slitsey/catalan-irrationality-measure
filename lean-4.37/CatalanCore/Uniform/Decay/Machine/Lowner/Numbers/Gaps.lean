module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Bands

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
variable {D : ClassDRationalDesign} (n : Numbers D)

/-- Consecutive algebraic cuts in complementary gaps. The tests defining this
list range only over the finite cut and occupied-band lists. -/
noncomputable def gapPairs : List (ℝ × ℝ) := by
  classical
  let cuts := densityCuts n.data n.J
  exact (cuts.toList.product cuts.toList).filter fun iv => iv.1 < iv.2 ∧
    (∀ q ∈ cuts, q ≤ iv.1 ∨ iv.2 ≤ q) ∧
    (∀ bv ∈ n.intervals, iv.2 ≤ bv.1 ∨ bv.2 ≤ iv.1)

noncomputable def gapWeight (iv : ℝ × ℝ) : ℝ :=
  prospectiveDensity n.data n.toNumbersAlgebra.phase n.J ((iv.1+iv.2)/2) +
    nodeDensity n.data.e ((iv.1+iv.2)/2)

noncomputable def gaps : List Piece := n.gapPairs.map fun iv => ⟨n.gapWeight iv,iv.1,iv.2⟩

 theorem gap_pair_properties {iv : ℝ × ℝ} (hi : iv ∈ n.gapPairs) :
    iv.1 < iv.2 ∧ (∀ q ∈ densityCuts n.data n.J, q ≤ iv.1 ∨ iv.2 ≤ q) ∧
    (∀ bv ∈ n.intervals, iv.2 ≤ bv.1 ∨ bv.2 ≤ iv.1) := by
  classical
  exact of_decide_eq_true (List.mem_filter.mp hi).2

 theorem gaps_valid : ∀ B ∈ n.gaps, 0 ≤ B.w ∧ B.lo ≤ B.hi := by
  intro B hB
  obtain ⟨iv,hi,rfl⟩ := List.mem_map.mp hB
  exact ⟨add_nonneg (n.density_nonnegative _) (nodeDensity_nonnegative _ _),
    (n.gap_pair_properties hi).1.le⟩

 theorem gap_point_regular {iv : ℝ × ℝ} (hi : iv ∈ n.gapPairs) {x : ℝ} (hx : x ∈ Ioo iv.1 iv.2) :
    x ∈ baseUncharged n.data ∧ ∀ bv ∈ n.intervals, x ∉ Icc bv.1 bv.2 := by
  classical
  have hc := n.gap_pair_properties hi
  have hnot : x ∉ densityCuts n.data n.J := by
    intro h
    rcases hc.2.1 x h with hh | hh <;> linarith [hx.1,hx.2]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro hP
    have hp : n.data.P.eval x=0 := by rw [eval_real] at hP; exact_mod_cast hP
    have hr := (Polynomial.mem_roots (P_polynomial_ne_zero n.data n.admissible)).mpr hp
    exact hnot (by simp [densityCuts,hr])
  · intro hh
    exact hnot (by simp [densityCuts,hh])
  · intro hh
    exact hnot (by simp [densityCuts,hh])
  · intro bv hb hxb
    rcases hc.2.2 bv hb with hh | hh <;> linarith [hx.1,hx.2,hxb.1,hxb.2]

/-- The combined real density is constant on every listed gap. -/
theorem gap_density_constant {iv : ℝ × ℝ} (hi : iv ∈ n.gapPairs) {x : ℝ} (hx : x ∈ Ioo iv.1 iv.2) :
    prospectiveDensity n.data n.toNumbersAlgebra.phase n.J x+nodeDensity n.data.e x=n.gapWeight iv := by
  classical
  let q := (iv.1+iv.2)/2
  have hq : q ∈ Ioo iv.1 iv.2 := by
    constructor <;> dsimp only [q] <;> linarith [(n.gap_pair_properties hi).1]
  have hm := n.gap_point_regular hi hq
  have hp := n.gap_point_regular hi hx
  have hphase := rawPhase_constant_on_gap n.data n.toNumbersAlgebra.certificate n.admissible
    n.toNumbersAlgebra.phase_spec.1.continuousOn n.toNumbersAlgebra.phase_spec.2.1
    (convex_Ioo iv.1 iv.2).isPreconnected (fun y hy => (n.gap_point_regular hi hy).1)
    (fun y hy bv hb hyo => (n.gap_point_regular hi hy).2 bv hb ⟨hyo.1.le,hyo.2.le⟩) hq x hx
  obtain ⟨p,hpat,hqp⟩ := exists_gapPattern n.data n.toNumbersAlgebra.certificate n.J hm.1 hm.2
  have hxp : x ∈ gapCell n.data n.toNumbersAlgebra.certificate n.J p := by
    refine ⟨?_,hp.1,hp.2⟩
    intro c hc
    have hcmp : c ≤ x ↔ c ≤ q := by
      rcases (n.gap_pair_properties hi).2.1 c hc with hh | hh
      · exact iff_of_true (hh.trans hx.1.le) (hh.trans hq.1.le)
      · exact iff_of_false (not_le.mpr (hx.2.trans_le hh)) (not_le.mpr (hq.2.trans_le hh))
    exact (hqp.1 c hc).trans hcmp.symm
  obtain ⟨hnode,hside⟩ := gapCell_coefficients n.data n.toNumbersAlgebra.certificate n.J hxp hqp
  rw [prospectiveDensity_eq _ _ _ hp.1]
  change 1+nodeDensity n.data.e x+sideFactor n.J x*(rawPhase n.data n.toNumbersAlgebra.phase x).im+
    nodeDensity n.data.e x=n.gapWeight iv
  rw [hnode,hside,hphase]
  change _=prospectiveDensity n.data n.toNumbersAlgebra.phase n.J q+nodeDensity n.data.e q
  rw [prospectiveDensity_eq _ _ _ hm.1]
  rfl

#print axioms gaps_valid
#print axioms gap_density_constant
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
