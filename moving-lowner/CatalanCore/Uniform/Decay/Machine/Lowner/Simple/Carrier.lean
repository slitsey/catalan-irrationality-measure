module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Design
public import CatalanCore.Uniform.Root.ClassDRow11Measure
public import CatalanCore.Uniform.Root.ClassDRow15Measure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

 theorem normalized_suffix (p : Parameters) :
    armModeRankSuffix ⟨p.c/(1+p.c),[(1,p.g/(1+p.c))]⟩=p.c := by
  have hc : 1+p.c ≠ 0 := by linarith [p.c_pos]
  unfold armModeRankSuffix
  dsimp
  field_simp
  <;> ring

 theorem normalized_move (p : Parameters) (x : ℚ) :
    armModeRankMove ⟨p.c/(1+p.c),[(1,p.g/(1+p.c))]⟩ x=if x=1 then p.g else 0 := by
  have hc : 1+p.c ≠ 0 := by linarith [p.c_pos]
  unfold armModeRankMove TranslatedArmMode.moveOf
  by_cases hx : x=1
  · subst x
    simp
    field_simp
    <;> ring
  · simp [hx,Ne.symm hx]

/-- Every arithmetic descriptor with this two-pole table has the same continuous design data. -/
theorem designData_of_descriptor (p : Parameters) (F : TranslatedArmDesign)
    (hc : F.Covers) (hl : ArmCarrierLattice F) (offset : ℚ) (ho : offset ≠ 1)
    (ht : F.collectedTerms=[(offset,1,1),(1,1,-1)])
    (hm : armCarrierMode F=⟨p.c/(1+p.c),[(1,p.g/(1+p.c))]⟩) :
    DesignData p (armRationalCarrier F hc hl) := by
  have hlen : F.collectedTerms.length=2 := by rw [ht]; rfl
  refine ⟨?_,hlen,?_,?_⟩
  · change CatalanCore.Uniform.Content.Shape.altGeom _ _ = _
    congr 1
    rw [hm,normalized_suffix]
  · intro ⟨i,hi⟩
    have hi' : i<2 := by
      change i<F.collectedTerms.length at hi
      simpa only [hlen] using hi
    change (armCarrierTerm F ⟨i,hi⟩).2.1=1
    interval_cases i <;> simp [armCarrierTerm,ht]
  · intro ⟨i,hi⟩
    have hi' : i<2 := by
      change i<F.collectedTerms.length at hi
      simpa only [hlen] using hi
    change armModeRankMove (armCarrierMode F) (armCarrierTerm F ⟨i,hi⟩).1=_
    rw [hm]
    interval_cases i <;> simp [armCarrierTerm,ht,normalized_move,ho]

namespace Rows
noncomputable abbrev row11Design (a : ℕ) (ha : 1≤a) (hb : a≤6) : ClassDRationalDesign :=
  let data := trigammaSeventhsSubZeta2CarrierData a ha hb
  armRationalCarrier (trigammaSeventhsSubZeta2Arm a) data.covers data.lattice

noncomputable abbrev row15Design (s : ℚ) (hs : s=1/4 ∨ s=3/4) : ClassDRationalDesign :=
  let data := catalanShiftFivePi2Over48CarrierData s hs
  armRationalCarrier (catalanShiftFivePi2Over48Arm s) data.covers data.lattice

 theorem row11_design (a : ℕ) (ha : 1≤a) (hb : a≤6) : DesignData row11 (row11Design a ha hb) := by
  apply designData_of_descriptor row11 _ _ _ ((a:ℚ)/7)
  · have hh : (a:ℚ)<7 := by exact_mod_cast (show a<7 by omega)
    linarith
  · interval_cases a <;> decide +kernel
  · rfl

 theorem row15_design (s : ℚ) (hs : s=1/4 ∨ s=3/4) : DesignData row15 (row15Design s hs) := by
  apply designData_of_descriptor row15 _ _ _ s
  · rcases hs with rfl|rfl <;> norm_num
  · rcases hs with rfl|rfl <;> decide +kernel
  · rfl
end Rows
#print axioms Rows.row11_design
#print axioms Rows.row15_design
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple

