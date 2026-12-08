module
public import CatalanCore.Uniform.Decay.Machine.Lowner.GroupJetKernel
public import CatalanCore.Uniform.Decay.Machine.Lowner.GroupHelperSlots
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

abbrev GroupedResidueLabel (D : ClassDRationalDesign) :=
  Σ g : HelperGroup D,ℕ × Fin (helperGroupOrder D g.val)

noncomputable def groupedResidueCenter (D : ClassDRationalDesign) (q : GroupedResidueLabel D) : ℂ :=
  -(q.2.1 : ℂ)-((D.pole q.1.val).offset : ℂ)

noncomputable def groupedResidueRow (D : ClassDRationalDesign) (a : ℕ) (q : GroupedResidueLabel D) : ℂ :=
  groupJetLinear D q.1 q.2.2 (groupJetVector D q.1 a q.2.1)

noncomputable def groupedResidueWeight (D : ClassDRationalDesign) (r : ℕ)
    (q : GroupedResidueLabel D) : ℂ :=
  (if (D.pole q.1.val).head r≤q.2.1 then 1 else -1)*groupJetWeight D q.1 q.2.2

noncomputable def groupedResidueLabels (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) :
    Finset (GroupedResidueLabel D) := by
  classical
  exact Finset.univ.sigma (fun g : HelperGroup D =>
    (Finset.Ico ((D.pole g.val).head r) (D.crossingCut x g.val) ∪
      Finset.Ico (D.crossingCut x g.val) ((D.pole g.val).head r)).product Finset.univ)

noncomputable def groupedResidueHelper (D : ClassDRationalDesign) (q : GroupedResidueLabel D) :
    KeptHelper D := groupHelperKept D ⟨q.1,q.2.2⟩

theorem groupedResidue_kernel (D : ClassDRationalDesign) (g : HelperGroup D) (a b k : ℕ) :
    (∑ s : Fin (helperGroupOrder D g.val),groupJetWeight D g s*
      groupedResidueRow D a ⟨g,k,s⟩*groupedResidueRow D b ⟨g,k,s⟩) =
    ∑ j : HelperGroupMembers D g,((D.pole j.val).atom a b k : ℂ) :=
  groupJet_kernel_eq D g a b k

theorem groupedResidue_same_helper (D : ClassDRationalDesign) (q : GroupedResidueLabel D) :
    SameHelperHead D (groupedResidueHelper D q).1 q.1.val := groupHelperKept_same D ⟨q.1,q.2.2⟩

theorem groupedResidue_helper_slot (D : ClassDRationalDesign) (q : GroupedResidueLabel D) :
    (groupedResidueHelper D q).2.val.val=q.2.2.val := groupHelperKept_slot D ⟨q.1,q.2.2⟩

theorem groupedResidueWeight_norm (D : ClassDRationalDesign) (r : ℕ) (q : GroupedResidueLabel D) :
    ‖groupedResidueWeight D r q‖=1 := by
  simp only [groupedResidueWeight,groupJetWeight,mul_one]
  split_ifs <;> simp

theorem groupedResidueWeight_bound (D : ClassDRationalDesign) (r : ℕ) (q : GroupedResidueLabel D) :
    ‖groupedResidueWeight D r q‖≤1+∑ j,‖((D.pole j).weight : ℂ)‖ := by
  rw [groupedResidueWeight_norm]
  have hs : 0≤∑ j,‖((D.pole j).weight : ℂ)‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  linarith

#print axioms groupedResidue_kernel
end CatalanCore.Uniform.Decay.Machine.Lowner
