module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperGroupEquiv
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

noncomputable def maximalGroupPole (D : ClassDRationalDesign) (g : HelperGroup D) :
    HelperGroupMembers D g := Classical.choose (helperGroupOrder_max D g)

theorem maximalGroupPole_order (D : ClassDRationalDesign) (g : HelperGroup D) :
    (D.pole (maximalGroupPole D g).val).order=helperGroupOrder D g.val :=
  Classical.choose_spec (helperGroupOrder_max D g)

noncomputable def groupHelperRaw (D : ClassDRationalDesign) (h : GroupHelper D) : RawHelper D :=
  ⟨(maximalGroupPole D h.1).val,⟨h.2.val,by rw [maximalGroupPole_order]; exact h.2.isLt⟩⟩

noncomputable def groupHelperKept (D : ClassDRationalDesign) (h : GroupHelper D) : KeptHelper D :=
  keptHelperOf D (groupHelperRaw D h)

theorem groupHelperKept_same (D : ClassDRationalDesign) (h : GroupHelper D) :
    SameHelperHead D (groupHelperKept D h).1 h.1.val := by
  have hs := keptHelperOf_spec D (groupHelperRaw D h)
  exact (show SameHelperHead D (groupHelperKept D h).1 (maximalGroupPole D h.1).val from
    ⟨hs.1,hs.2.1,hs.2.2.1⟩).trans (maximalGroupPole D h.1).property

theorem groupHelperKept_slot (D : ClassDRationalDesign) (h : GroupHelper D) :
    (groupHelperKept D h).2.val.val=h.2.val := (keptHelperOf_spec D (groupHelperRaw D h)).2.2.2

theorem groupHelperKept_group (D : ClassDRationalDesign) (h : GroupHelper D) :
    helperGroupOf D (groupHelperKept D h).1=h.1 :=
  (helperGroupOf_eq_iff D _ h.1).mpr (groupHelperKept_same D h)

theorem groupHelperKept_injective (D : ClassDRationalDesign) : Function.Injective (groupHelperKept D) := by
  intro a b he
  have hg : a.1=b.1 := by
    rw [← groupHelperKept_group D a,← groupHelperKept_group D b]
    exact congrArg (fun h : KeptHelper D => helperGroupOf D h.1) he
  have hs : a.2.val=b.2.val := by
    rw [← groupHelperKept_slot D a,← groupHelperKept_slot D b]
    exact congrArg (fun h : KeptHelper D => h.2.val.val) he
  rcases a with ⟨g,s⟩
  rcases b with ⟨g',t⟩
  dsimp only at hg hs
  subst g'
  have hst : s=t := Fin.ext hs
  subst t
  rfl

noncomputable def keptHelperGroup (D : ClassDRationalDesign) (h : KeptHelper D) : GroupHelper D :=
  ⟨helperGroupOf D h.1,⟨h.2.val.val,h.2.val.isLt.trans_le
    (helperGroupOrder_le D _ h.1 (helperHeadRepresentative_same D h.1).symm)⟩⟩

theorem groupHelperKept_surjective (D : ClassDRationalDesign) : Function.Surjective (groupHelperKept D) := by
  intro h
  refine ⟨keptHelperGroup D h,?_⟩
  have hs := (groupHelperKept_same D (keptHelperGroup D h)).trans (helperHeadRepresentative_same D h.1)
  exact keptHelper_unique D _ h hs.1 hs.2.1 hs.2.2 (groupHelperKept_slot D (keptHelperGroup D h))

noncomputable def groupHelperEquivKept (D : ClassDRationalDesign) : GroupHelper D ≃ KeptHelper D :=
  Equiv.ofBijective (groupHelperKept D) ⟨groupHelperKept_injective D,groupHelperKept_surjective D⟩

#print axioms groupHelperEquivKept
end CatalanCore.Uniform.Decay.Machine.Lowner
