module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Helpers.Core
public import Mathlib.Data.List.Nodup
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Helpers
open Lowner
open CatalanCore.Uniform.Decay.Class

def entryCheck (D : ClassDRationalDesign) (e : ℕ×ℕ) : Bool :=
  if hj : e.1<D.poleCount then
    decide (e.2<(D.pole ⟨e.1,hj⟩).order) && keptCheck D ⟨e.1,hj⟩ e.2
  else false

theorem entry_spec (D : ClassDRationalDesign) (e : ℕ×ℕ) (hc : entryCheck D e=true) :
    ∃ hj : e.1<D.poleCount,e.2<(D.pole ⟨e.1,hj⟩).order ∧ keptCheck D ⟨e.1,hj⟩ e.2=true := by
  unfold entryCheck at hc
  split at hc
  next hj =>
    have hs : e.2<(D.pole ⟨e.1,hj⟩).order ∧ keptCheck D ⟨e.1,hj⟩ e.2=true := by
      simpa only [Bool.and_eq_true,decide_eq_true_eq] using hc
    exact ⟨hj,hs⟩
  next hj => simp at hc

noncomputable def entryHelper (D : ClassDRationalDesign) (e : ℕ×ℕ) (hc : entryCheck D e=true) : Helper D :=
  let hs := entry_spec D e hc
  let hj := Classical.choose hs
  let hb := Classical.choose_spec hs
  ⟨⟨e.1,hj⟩,⟨⟨e.2,hb.1⟩,keptCheck_sound D _ e.2 hb.2⟩⟩

theorem entry_key (D : ClassDRationalDesign) (e : ℕ×ℕ) (hc : entryCheck D e=true) :
    key (entryHelper D e hc)=e := by cases e; rfl

def coverageCheck (D : ClassDRationalDesign) (table : List (ℕ×ℕ)) : Bool :=
  (List.finRange D.poleCount).all (fun j => (List.finRange (D.pole j).order).all
    (fun s => decide (keptCheck D j s.val=true → (j.val,s.val) ∈ table)))

def tableCheck (D : ClassDRationalDesign) (table : List (ℕ×ℕ)) : Bool :=
  table.all (entryCheck D) && decide table.Nodup && coverageCheck D table

theorem table_spec (D : ClassDRationalDesign) (table : List (ℕ×ℕ)) (hc : tableCheck D table=true) :
    table.all (entryCheck D)=true ∧ table.Nodup ∧ coverageCheck D table=true := by
  simpa only [tableCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc

noncomputable def helperAt (D : ClassDRationalDesign) (table : List (ℕ×ℕ)) (hc : tableCheck D table=true)
    (i : Fin table.length) : Helper D :=
  entryHelper D (table.get i) (List.all_eq_true.mp (table_spec D table hc).1 _ (List.get_mem table i))

theorem helperAt_key (D : ClassDRationalDesign) (table : List (ℕ×ℕ)) (hc : tableCheck D table=true)
    (i : Fin table.length) : key (helperAt D table hc i)=table.get i := entry_key D _ _

theorem helperAt_bijective (D : ClassDRationalDesign) (hexact : ∀ j,(D.pole j).headError=0)
    (table : List (ℕ×ℕ)) (hc : tableCheck D table=true) : Function.Bijective (helperAt D table hc) := by
  have hs := table_spec D table hc
  constructor
  · intro i j he
    apply hs.2.1.injective_get
    rw [←helperAt_key D table hc i,←helperAt_key D table hc j]
    exact congrArg key he
  · intro h
    have hk : keptCheck D h.1 h.2.val.val=true := keptCheck_complete D hexact h.1 _ h.2.property
    have hcov := List.all_eq_true.mp hs.2.2 h.1 (List.mem_finRange _)
    have hmem : key h ∈ table :=
      of_decide_eq_true (List.all_eq_true.mp hcov h.2.val (List.mem_finRange _)) hk
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
    refine ⟨i,key_injective D ?_⟩
    rw [helperAt_key,hi]

noncomputable def equiv (D : ClassDRationalDesign) (hexact : ∀ j,(D.pole j).headError=0)
    (table : List (ℕ×ℕ)) (hc : tableCheck D table=true) : Helper D ≃ Fin table.length :=
  (Equiv.ofBijective (helperAt D table hc) (helperAt_bijective D hexact table hc)).symm

/-- Rejected input still has a total typed constructor. On accepted input the
inverse is the explicit table, so endpoint headsCheck reduces in the kernel. -/
noncomputable def count (D : ClassDRationalDesign) (table : List (ℕ×ℕ)) : ℕ :=
  if tableCheck D table then table.length else Fintype.card (Helper D)

noncomputable def index (D : ClassDRationalDesign) (hexact : ∀ j,(D.pole j).headError=0)
    (table : List (ℕ×ℕ)) : Helper D ≃ Fin (count D table) := by
  classical
  unfold count
  split_ifs with hc
  · exact equiv D hexact table hc
  · exact Fintype.equivFin (Helper D)

#print axioms entry_key
#print axioms helperAt_bijective
#print axioms index
end CatalanCore.Uniform.Decay.Machine.Direct.Helpers
