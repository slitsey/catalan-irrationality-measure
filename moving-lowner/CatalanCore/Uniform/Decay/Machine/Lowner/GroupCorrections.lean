module
public import CatalanCore.Uniform.Decay.Machine.Lowner.GroupedResidues
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

private theorem grouped_correction_sum (D : ClassDRationalDesign) (r a b : ℕ) (x : ℝ) :
    (∑ q∈groupedResidueLabels D r x,groupedResidueWeight D r q*groupedResidueRow D a q*
      groupedResidueRow D b q) =
    ∑ g : HelperGroup D,
      ((∑ k∈Finset.Ico ((D.pole g.val).head r) (D.crossingCut x g.val),
        ∑ j : HelperGroupMembers D g,((D.pole j.val).atom a b k : ℂ))-
       ∑ k∈Finset.Ico (D.crossingCut x g.val) ((D.pole g.val).head r),
        ∑ j : HelperGroupMembers D g,((D.pole j.val).atom a b k : ℂ)) := by
  classical
  rw [groupedResidueLabels,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro g _
  let P := Finset.Ico ((D.pole g.val).head r) (D.crossingCut x g.val)
  let N := Finset.Ico (D.crossingCut x g.val) ((D.pole g.val).head r)
  have hd : Disjoint P N := by
    refine Finset.disjoint_left.mpr (fun k hk hl => ?_)
    have hp := (Finset.mem_Ico.mp hk).1
    have hn := (Finset.mem_Ico.mp hl).2
    omega
  rw [Finset.product_eq_sprod,Finset.sum_product,Finset.sum_union hd,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hhead := (Finset.mem_Ico.mp hk).1
    simp only [groupedResidueWeight,if_pos hhead,one_mul]
    exact groupedResidue_kernel D g a b k
  · apply Finset.sum_congr rfl
    intro k hk
    have hhead := not_le_of_gt (Finset.mem_Ico.mp hk).2
    simp only [groupedResidueWeight,if_neg hhead,neg_mul,one_mul,Finset.sum_neg_distrib]
    rw [groupedResidue_kernel]

/-- The compressed carrier has exactly the original signed residue correction. -/
theorem grouped_residue_sum_eq_original (D : ClassDRationalDesign) (r a b : ℕ) (x : ℝ) :
    (∑ q∈groupedResidueLabels D r x,groupedResidueWeight D r q*groupedResidueRow D a q*
      groupedResidueRow D b q) =
    ∑ q∈D.residueLabels r x,D.residueWeight r q*D.residueRow a q*D.residueRow b q := by
  classical
  let F (j : Fin D.poleCount) : ℂ :=
    (∑ k∈Finset.Ico ((D.pole j).head r) (D.crossingCut x j),((D.pole j).atom a b k : ℂ))-
    ∑ k∈Finset.Ico (D.crossingCut x j) ((D.pole j).head r),((D.pole j).atom a b k : ℂ)
  have hgroup (g : HelperGroup D) :
      (∑ j : HelperGroupMembers D g,F j.val) =
      (∑ k∈Finset.Ico ((D.pole g.val).head r) (D.crossingCut x g.val),
        ∑ j : HelperGroupMembers D g,((D.pole j.val).atom a b k : ℂ))-
      ∑ k∈Finset.Ico (D.crossingCut x g.val) ((D.pole g.val).head r),
        ∑ j : HelperGroupMembers D g,((D.pole j.val).atom a b k : ℂ) := by
    have hhead (j : HelperGroupMembers D g) : (D.pole j.val).head=(D.pole g.val).head := j.property.2.2
    have hcut (j : HelperGroupMembers D g) : D.crossingCut x j.val=D.crossingCut x g.val := by
      simp only [ClassDRationalDesign.crossingCut,j.property.1]
    dsimp [F]
    simp_rw [hhead,hcut]
    rw [Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_comm
  rw [grouped_correction_sum,D.residue_sum_eq_correction]
  simp only [Complex.ofReal_sub,Complex.ofReal_sum]
  change _ = ∑ j,F j
  rw [← sum_helperGroups D F]
  apply Finset.sum_congr rfl
  intro g _
  exact (hgroup g).symm

#print axioms grouped_residue_sum_eq_original
end CatalanCore.Uniform.Decay.Machine.Lowner
