module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Data
public import Mathlib.Data.Finset.Max
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

abbrev RawHelper (D : ClassDRationalDesign) := Σ j : Fin D.poleCount,Fin (D.pole j).order

abbrev HelperGeometryData (m : ℕ) := Fin m → ℕ × ℚ × ℚ × (ℕ → ℕ)

def helperGeometryData (D : ClassDRationalDesign) : HelperGeometryData D.poleCount :=
  fun j => ((D.pole j).order,(D.pole j).offset,(D.pole j).headRate,(D.pole j).head)

/-- The earliest term that contains this derivative slot represents its offset/head class. -/
def SlotKeptData {m : ℕ} (v : HelperGeometryData m) (j : Fin m) (s : ℕ) : Prop :=
  ∀ l : Fin m,l<j → (v l).2.1=(v j).2.1 → (v l).2.2.1=(v j).2.2.1 →
    (v l).2.2.2=(v j).2.2.2 → s<(v l).1 → False

def SlotKept (D : ClassDRationalDesign) (j : Fin D.poleCount) (s : ℕ) : Prop :=
  SlotKeptData (helperGeometryData D) j s

abbrev KeptHelperData (m : ℕ) (v : HelperGeometryData m) :=
  Σ j : Fin m,{s : Fin (v j).1 // SlotKeptData v j s.val}

abbrev KeptHelper (D : ClassDRationalDesign) := KeptHelperData D.poleCount (helperGeometryData D)

noncomputable instance keptSlots_fintype {m : ℕ} (v : HelperGeometryData m) (j : Fin m) :
    Fintype {s : Fin (v j).1 // SlotKeptData v j s.val} := Fintype.ofFinite _

noncomputable def slotCandidates (D : ClassDRationalDesign) (j : Fin D.poleCount) (s : ℕ) :
    Finset (Fin D.poleCount) := by
  classical
  exact Finset.univ.filter fun l => (D.pole l).offset=(D.pole j).offset ∧
    (D.pole l).headRate=(D.pole j).headRate ∧ (D.pole l).head=(D.pole j).head ∧ s<(D.pole l).order

theorem slotCandidates_self (D : ClassDRationalDesign) (h : RawHelper D) :
    h.1∈slotCandidates D h.1 h.2.val := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl,rfl,h.2.isLt⟩

noncomputable def slotRepresentative (D : ClassDRationalDesign) (h : RawHelper D) : Fin D.poleCount :=
  (slotCandidates D h.1 h.2.val).min' ⟨h.1,slotCandidates_self D h⟩

theorem slotRepresentative_mem (D : ClassDRationalDesign) (h : RawHelper D) :
    slotRepresentative D h∈slotCandidates D h.1 h.2.val := Finset.min'_mem _ _

theorem slotRepresentative_spec (D : ClassDRationalDesign) (h : RawHelper D) :
    (D.pole (slotRepresentative D h)).offset=(D.pole h.1).offset ∧
    (D.pole (slotRepresentative D h)).headRate=(D.pole h.1).headRate ∧
    (D.pole (slotRepresentative D h)).head=(D.pole h.1).head ∧
    h.2.val<(D.pole (slotRepresentative D h)).order := by
  classical
  exact (Finset.mem_filter.mp (slotRepresentative_mem D h)).2

theorem slotRepresentative_kept (D : ClassDRationalDesign) (h : RawHelper D) :
    SlotKept D (slotRepresentative D h) h.2.val := by
  classical
  intro l hlt hoff hrate hhead hord
  have hs := slotRepresentative_spec D h
  have hl : l∈slotCandidates D h.1 h.2.val :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hoff.trans hs.1,hrate.trans hs.2.1,hhead.trans hs.2.2.1,hord⟩
  have hle : slotRepresentative D h≤l := Finset.min'_le _ _ hl
  exact (not_lt_of_ge hle) hlt

noncomputable def keptHelperOf (D : ClassDRationalDesign) (h : RawHelper D) : KeptHelper D :=
  ⟨slotRepresentative D h,⟨⟨h.2.val,(slotRepresentative_spec D h).2.2.2⟩,slotRepresentative_kept D h⟩⟩

theorem keptHelperOf_spec (D : ClassDRationalDesign) (h : RawHelper D) :
    (D.pole (keptHelperOf D h).1).offset=(D.pole h.1).offset ∧
    (D.pole (keptHelperOf D h).1).headRate=(D.pole h.1).headRate ∧
    (D.pole (keptHelperOf D h).1).head=(D.pole h.1).head ∧
    (keptHelperOf D h).2.val.val=h.2.val :=
  ⟨(slotRepresentative_spec D h).1,(slotRepresentative_spec D h).2.1,
    (slotRepresentative_spec D h).2.2.1,rfl⟩

theorem keptHelper_unique (D : ClassDRationalDesign) (a b : KeptHelper D)
    (hoff : (D.pole a.1).offset=(D.pole b.1).offset)
    (hrate : (D.pole a.1).headRate=(D.pole b.1).headRate)
    (hhead : (D.pole a.1).head=(D.pole b.1).head)
    (hslot : a.2.val.val=b.2.val.val) : a=b := by
  rcases lt_trichotomy a.1 b.1 with hlt|heq|hlt
  · exact False.elim (b.2.property a.1 hlt hoff hrate hhead (by rw [← hslot]; exact a.2.val.isLt))
  · cases a with
    | mk j s =>
      cases b with
      | mk j' t =>
        dsimp at heq
        subst j'
        have hs : s=t := Subtype.ext (Fin.ext hslot)
        cases hs
        rfl
  · exact False.elim (a.2.property b.1 hlt hoff.symm hrate.symm hhead.symm
      (by rw [hslot]; exact b.2.val.isLt))

noncomputable def rawHelperOfKept (D : ClassDRationalDesign) (h : KeptHelper D) : RawHelper D :=
  ⟨h.1,h.2.val⟩

theorem keptHelperOf_self (D : ClassDRationalDesign) (h : KeptHelper D) :
    keptHelperOf D (rawHelperOfKept D h)=h := by
  have hs := keptHelperOf_spec D (rawHelperOfKept D h)
  exact keptHelper_unique D _ h hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

theorem keptHelperOf_surjective (D : ClassDRationalDesign) : Function.Surjective (keptHelperOf D) :=
  fun h => ⟨rawHelperOfKept D h,keptHelperOf_self D h⟩

theorem keptHelper_card_le_raw (D : ClassDRationalDesign) :
    Fintype.card (KeptHelper D)≤Fintype.card (RawHelper D) :=
  Fintype.card_le_of_injective (rawHelperOfKept D)
    (Function.LeftInverse.injective (keptHelperOf_self D))

#print axioms keptHelperOf_spec
#print axioms keptHelperOf_self
end CatalanCore.Uniform.Decay.Machine.Lowner
