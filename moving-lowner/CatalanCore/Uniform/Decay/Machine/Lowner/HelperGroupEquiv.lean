module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperGroups
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

theorem helperGroupOf_eq_iff (D : ClassDRationalDesign) (j : Fin D.poleCount) (g : HelperGroup D) :
    helperGroupOf D j=g ↔ SameHelperHead D j g.val := by
  constructor
  · intro h
    have he := congrArg Subtype.val h
    have hs := (helperHeadRepresentative_same D j).symm
    change helperHeadRepresentative D j=g.val at he
    rwa [← he]
  · intro h
    exact Subtype.ext ((helperHeadRepresentative_eq h).trans g.property)

abbrev HelperGroupMembers (D : ClassDRationalDesign) (g : HelperGroup D) :=
  {j : Fin D.poleCount // SameHelperHead D j g.val}

noncomputable instance helperGroupMembers_fintype (D : ClassDRationalDesign) (g : HelperGroup D) :
    Fintype (HelperGroupMembers D g) := Fintype.ofFinite _

noncomputable def helperGroupMemberEquiv (D : ClassDRationalDesign) :
    (Σ g : HelperGroup D,HelperGroupMembers D g) ≃ Fin D.poleCount where
  toFun h := h.2.val
  invFun j := ⟨helperGroupOf D j,⟨j,(helperHeadRepresentative_same D j).symm⟩⟩
  left_inv := by
    rintro ⟨g,⟨j,hj⟩⟩
    have hg := (helperGroupOf_eq_iff D j g).mpr hj
    cases hg
    rfl
  right_inv _ := rfl

@[simp] theorem helperGroupMemberEquiv_apply (D : ClassDRationalDesign)
    (h : Σ g : HelperGroup D,HelperGroupMembers D g) : helperGroupMemberEquiv D h=h.2.val := rfl

theorem sum_helperGroups (D : ClassDRationalDesign) {A : Type*} [AddCommMonoid A]
    (f : Fin D.poleCount → A) :
    (∑ g : HelperGroup D,∑ j : HelperGroupMembers D g,f j.val)=∑ j,f j := by
  classical
  simpa only [Fintype.sum_sigma,helperGroupMemberEquiv_apply] using
    (helperGroupMemberEquiv D).sum_comp f

theorem helperGroupOrder_member (D : ClassDRationalDesign) (g : HelperGroup D)
    (j : HelperGroupMembers D g) : (D.pole j.val).order≤helperGroupOrder D g.val :=
  helperGroupOrder_le D g.val j.val j.property

theorem helperGroupOrder_max (D : ClassDRationalDesign) (g : HelperGroup D) :
    ∃ j : HelperGroupMembers D g,(D.pole j.val).order=helperGroupOrder D g.val := by
  classical
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup (helperHeadIndices D g.val)
    ⟨g.val,helperHeadIndices_self D g.val⟩ (fun l => (D.pole l).order)
  exact ⟨⟨j,(Finset.mem_filter.mp hj).2⟩,he.symm⟩

#print axioms helperGroupMemberEquiv
#print axioms sum_helperGroups
end CatalanCore.Uniform.Decay.Machine.Lowner
