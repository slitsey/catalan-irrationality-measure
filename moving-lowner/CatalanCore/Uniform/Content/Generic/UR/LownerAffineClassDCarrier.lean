module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffinePlaneDescriptors
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDNamedCentre
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePlaneDescriptors

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.ClassD

open Finset Filter
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore.Uniform.Decay.Class

private theorem affinePlane_lattice (A : TranslatedArmAffineDesign) (T : ℚ)
    (hT : A.PreservesSupport T) (hOne : A.PreservesSupport 1)
    (L : ArmCarrierLattice (A.specialize 1)) : ArmCarrierLattice (A.specialize T) where
  even := L.even
  suffix_eq := L.suffix_eq
  move_eq t ht := by
    rw [A.collectedTerms_specialize T hT] at ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    have hAt : (z.1, z.2.1, z.2.2.1 + z.2.2.2 * 1) ∈ (A.specialize 1).collectedTerms := by
      rw [A.collectedTerms_specialize 1 hOne]
      exact List.mem_map.mpr ⟨z,hz,rfl⟩
    exact L.move_eq (z.1, z.2.1, z.2.2.1 + z.2.2.2 * 1) hAt

private theorem affinePlane_degree (D : TranslatedArmDesign) (hD : D.Covers)
    (L : ArmCarrierLattice D) (hOne : ∀ t ∈ D.collectedTerms, t.2.1 = 1) :
    (armRationalCarrier D hD L).effectiveStepDegree =
      (D.collectedTerms.map Prod.fst).toFinset.card := by
  classical
  let liftOffset (i : Fin D.collectedTerms.length) := (armCarrierTerm D i).1
  have hCard : (Finset.univ.image liftOffset) = (D.collectedTerms.map Prod.fst).toFinset := by
    ext s
    rw [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨armCarrierTerm D i,armCarrierTerm_mem D i,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp ht
      exact ⟨⟨i,hi⟩,Finset.mem_univ _,congrArg Prod.fst hEq⟩
  change (∑ s ∈ (Finset.univ.image liftOffset),
    (Finset.univ.filter fun i => liftOffset i = s).sup fun i => (armCarrierTerm D i).2.1) = _
  rw [← hCard]
  have hSum : (∑ s ∈ (Finset.univ.image liftOffset),
      (Finset.univ.filter fun i => liftOffset i = s).sup fun i => (armCarrierTerm D i).2.1) =
      ∑ _s ∈ (Finset.univ.image liftOffset), (1 : ℕ) := by
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      exact (hOne (armCarrierTerm D j) (armCarrierTerm_mem D j)).le
    · have hm : i ∈ Finset.univ.filter (fun j => liftOffset j = liftOffset i) :=
        Finset.mem_filter.mpr ⟨hi,rfl⟩
      simpa only [hOne (armCarrierTerm D i) (armCarrierTerm_mem D i)] using
        (Finset.le_sup (f := fun j => (armCarrierTerm D j).2.1) hm)
  rw [hSum]
  simp

private theorem affinePlane_specializedTerms (A : TranslatedArmAffineDesign) (s T : ℚ)
    (hT : A.PreservesSupport T) (hTerms : A.collectedTerms = planeWeights s) :
    (A.specialize T).collectedTerms = [(s,1,1),(1/2,1,T),(1,1,-1-T)] := by
  rw [A.collectedTerms_specialize T hT, hTerms]
  simp [planeWeights, sub_eq_add_neg]

private theorem affinePlane_carrierData (A : TranslatedArmAffineDesign) (s T : ℚ)
    (hA : A.SimpleCovers) (hT : A.PreservesSupport T) (hOne : A.PreservesSupport 1)
    (hTerms : A.collectedTerms = planeWeights s)
    (hOffsets : ({s, (1/2 : ℚ), 1} : Finset ℚ).card = 3)
    (hDepth : A.depth = 1) (L : ArmCarrierLattice (A.specialize 1)) :
    ArmOrderOneCarrierData (A.specialize T) := by
  let D := A.specialize T
  have hD := A.specialize_covers hA T hT
  have hL := affinePlane_lattice A T hT hOne L
  have hList := affinePlane_specializedTerms A s T hT hTerms
  have hOrder : ∀ t ∈ D.collectedTerms, t.2.1 = 1 := by
    change ∀ t ∈ (A.specialize T).collectedTerms, t.2.1 = 1
    simp [hList]
  have hCount : (D.collectedTerms.map Prod.fst).toFinset.card = 3 := by
    change ((A.specialize T).collectedTerms.map Prod.fst).toFinset.card = 3
    rw [hList]
    simpa using hOffsets
  have hDeg : (armRationalCarrier D hD hL).effectiveStepDegree = 3 :=
    (affinePlane_degree D hD hL hOrder).trans hCount
  exact ⟨hD,hL,by rw [hDeg]; decide,by
    change (armRationalCarrier D hD hL).effectiveStepDegree / 2 ≤ A.depth
    rw [hDeg,hDepth]⟩

/-- The third-phase plane uses the same depth-one N02 carrier as the
order-one roots throughout its support-preserving slopes. -/
theorem chiThreeAffinePlane_carrierData (s T : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (hT : (chiThreeAffinePlane s).PreservesSupport T) :
    ArmOrderOneCarrierData ((chiThreeAffinePlane s).specialize T) := by
  refine affinePlane_carrierData _ s T (chiThreeAffinePlane_covers s hs) hT
    ((chiThreeAffinePlane_preservesSupport s 1 hs).2 (by norm_num)) ?_ ?_ rfl ?_
  · rcases hs with hs | hs <;> subst s <;> decide +kernel
  · rcases hs with hs | hs <;> subst s <;> decide +kernel
  · rcases hs with hs | hs <;> subst s <;> decide +kernel

/-- The fifth-phase plane also has step degree three at depth one. -/
theorem trigammaFifthsAffinePlane_carrierData (a : ℕ) (T : ℚ) (ha : 1 ≤ a) (hb : a ≤ 4)
    (hT : (trigammaFifthsAffinePlane a).PreservesSupport T) :
    ArmOrderOneCarrierData ((trigammaFifthsAffinePlane a).specialize T) := by
  refine affinePlane_carrierData _ ((a : ℚ) / 5) T (trigammaFifthsAffinePlane_covers a ha hb) hT
    ((trigammaFifthsAffinePlane_preservesSupport a 1 ha hb).2 (by norm_num)) ?_ ?_ rfl ?_
  · interval_cases a <;> decide +kernel
  · interval_cases a <;> decide +kernel
  · interval_cases a <;> decide +kernel

#print axioms chiThreeAffinePlane_carrierData
#print axioms trigammaFifthsAffinePlane_carrierData

end CatalanCore.Uniform.ClassD
