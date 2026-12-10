module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperSlots
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

/-- Equal arithmetic progression and equal actual moving cut. -/
def SameHelperHead (D : ClassDRationalDesign) (j l : Fin D.poleCount) : Prop :=
  (D.pole j).offset=(D.pole l).offset ∧ (D.pole j).headRate=(D.pole l).headRate ∧
    (D.pole j).head=(D.pole l).head

theorem SameHelperHead.refl (D : ClassDRationalDesign) (j : Fin D.poleCount) : SameHelperHead D j j :=
  ⟨rfl,rfl,rfl⟩

theorem SameHelperHead.symm {D : ClassDRationalDesign} {j l : Fin D.poleCount}
    (h : SameHelperHead D j l) : SameHelperHead D l j := ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

theorem SameHelperHead.trans {D : ClassDRationalDesign} {j l p : Fin D.poleCount}
    (h : SameHelperHead D j l) (h' : SameHelperHead D l p) : SameHelperHead D j p :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.trans h'.2.2⟩

noncomputable def helperHeadIndices (D : ClassDRationalDesign) (j : Fin D.poleCount) :
    Finset (Fin D.poleCount) := by
  classical
  exact Finset.univ.filter (fun l => SameHelperHead D l j)

theorem helperHeadIndices_self (D : ClassDRationalDesign) (j : Fin D.poleCount) :
    j∈helperHeadIndices D j := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,SameHelperHead.refl D j⟩

theorem helperHeadIndices_eq {D : ClassDRationalDesign} {j l : Fin D.poleCount}
    (h : SameHelperHead D j l) : helperHeadIndices D j=helperHeadIndices D l := by
  classical
  ext p
  simp only [helperHeadIndices,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun hp => hp.trans h,fun hp => hp.trans h.symm⟩

noncomputable def helperHeadRepresentative (D : ClassDRationalDesign) (j : Fin D.poleCount) :
    Fin D.poleCount := (helperHeadIndices D j).min' ⟨j,helperHeadIndices_self D j⟩

theorem helperHeadRepresentative_mem (D : ClassDRationalDesign) (j : Fin D.poleCount) :
    helperHeadRepresentative D j∈helperHeadIndices D j := Finset.min'_mem _ _

theorem helperHeadRepresentative_same (D : ClassDRationalDesign) (j : Fin D.poleCount) :
    SameHelperHead D (helperHeadRepresentative D j) j := by
  classical
  exact (Finset.mem_filter.mp (helperHeadRepresentative_mem D j)).2

theorem helperHeadRepresentative_eq {D : ClassDRationalDesign} {j l : Fin D.poleCount}
    (h : SameHelperHead D j l) : helperHeadRepresentative D j=helperHeadRepresentative D l := by
  unfold helperHeadRepresentative
  simp only [helperHeadIndices_eq h]

theorem helperHeadRepresentative_idem (D : ClassDRationalDesign) (j : Fin D.poleCount) :
    helperHeadRepresentative D (helperHeadRepresentative D j)=helperHeadRepresentative D j :=
  helperHeadRepresentative_eq (helperHeadRepresentative_same D j)

abbrev HelperGroup (D : ClassDRationalDesign) :=
  {j : Fin D.poleCount // helperHeadRepresentative D j=j}

noncomputable instance helperGroup_fintype (D : ClassDRationalDesign) : Fintype (HelperGroup D) :=
  Fintype.ofFinite _

noncomputable def helperGroupOf (D : ClassDRationalDesign) (j : Fin D.poleCount) : HelperGroup D :=
  ⟨helperHeadRepresentative D j,helperHeadRepresentative_idem D j⟩

noncomputable def helperGroupOrder (D : ClassDRationalDesign) (j : Fin D.poleCount) : ℕ :=
  (helperHeadIndices D j).sup (fun l => (D.pole l).order)

theorem helperGroupOrder_le (D : ClassDRationalDesign) (j l : Fin D.poleCount)
    (h : SameHelperHead D l j) : (D.pole l).order≤helperGroupOrder D j := by
  classical
  exact Finset.le_sup (f := fun i : Fin D.poleCount => (D.pole i).order)
    (show l∈helperHeadIndices D j from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem helperGroupOrder_pos (D : ClassDRationalDesign) (j : Fin D.poleCount) :
    0<helperGroupOrder D j := (D.pole j).order_pos.trans_le
      (helperGroupOrder_le D j j (SameHelperHead.refl D j))

theorem helperGroupOrder_eq {D : ClassDRationalDesign} {j l : Fin D.poleCount}
    (h : SameHelperHead D j l) : helperGroupOrder D j=helperGroupOrder D l := by
  unfold helperGroupOrder
  rw [helperHeadIndices_eq h]

abbrev GroupHelper (D : ClassDRationalDesign) :=
  Σ g : HelperGroup D,Fin (helperGroupOrder D g.val)

#print axioms helperHeadRepresentative_idem
#print axioms helperGroupOrder_pos
end CatalanCore.Uniform.Decay.Machine.Lowner
