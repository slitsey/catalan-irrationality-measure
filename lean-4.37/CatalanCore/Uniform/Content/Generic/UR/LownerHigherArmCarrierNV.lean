module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDCarrier
public import CatalanCore.Uniform.Root.ClassD.Descriptors
import all CatalanCore.Uniform.Root.ClassD.ArmPlaneCoefficientScale

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.ClassD
open Finset Filter
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

/- C23: instantiate the written rational-carrier N02, not a new NV proof.
   Degree counts the maximal order once at each offset (ClassDLownerStep).
   The finite offset/sup simplification follows LownerAffineClassDCarrier. -/
private theorem zeta3Higher_terms : zeta3TranslatedArm.collectedTerms = [(1,2,-1)] := by
  norm_num [zeta3TranslatedArm, TranslatedArmDesign.collectedTerms,
    TranslatedArmDesign.toCauchy, CauchyScheme.netCoeff, List.eraseDups_cons]

private theorem plane2Higher_terms (T : ℚ) :
    (zeta3Pi2PlaneArm T).collectedTerms =
      if T = 0 then [(1,2,-1)] else [(1/2,1,-T),(1,1,T),(1,2,-1)] := by
  by_cases h : T = 0
  · subst T
    norm_num [zeta3Pi2PlaneArm, TranslatedArmDesign.collectedTerms,
      TranslatedArmDesign.toCauchy, CauchyScheme.netCoeff, List.eraseDups_cons]
  · rw [if_neg h, plane2Terms T h]

theorem zeta3Higher_covers : zeta3TranslatedArm.Covers := by
  have hs : zeta3TranslatedArm.shifts = [1] := by
    rw [TranslatedArmDesign.shifts, zeta3Higher_terms]
    rfl
  unfold TranslatedArmDesign.Covers
  rw [zeta3Higher_terms, hs]
  norm_num [zeta3TranslatedArm, TranslatedArmMode.Covers]

theorem plane2Higher_covers (T : ℚ) : (zeta3Pi2PlaneArm T).Covers := by
  by_cases h : T = 0
  · subst T
    have ht : (zeta3Pi2PlaneArm 0).collectedTerms = [(1,2,-1)] := by
      rw [plane2Higher_terms, if_pos rfl]
    have hs : (zeta3Pi2PlaneArm 0).shifts = [1] := by
      rw [TranslatedArmDesign.shifts, ht]
      rfl
    unfold TranslatedArmDesign.Covers
    rw [ht, hs]
    norm_num [zeta3Pi2PlaneArm, TranslatedArmMode.Covers]
  · exact plane2Covers T h

theorem plane3Higher_covers (T : ℚ) : (zeta3Pi4PlaneArm T).Covers := plane3Covers T

theorem zeta3Higher_lattice : ArmCarrierLattice zeta3TranslatedArm where
  even := by norm_num [zeta3TranslatedArm]
  suffix_eq := by norm_num [armCarrierMode, zeta3TranslatedArm, armModeRankSuffix, armModeSuffixAt]
  move_eq := by
    intro t ht
    rw [zeta3Higher_terms] at ht
    simp only [List.mem_singleton] at ht
    subst t
    norm_num [armCarrierMode, zeta3TranslatedArm, armModeRankMove, armModeMoveAt,
      TranslatedArmMode.moveOf]

theorem plane2Higher_lattice (T : ℚ) : ArmCarrierLattice (zeta3Pi2PlaneArm T) where
  even := by norm_num [zeta3Pi2PlaneArm]
  suffix_eq := by norm_num [armCarrierMode, zeta3Pi2PlaneArm, armModeRankSuffix, armModeSuffixAt]
  move_eq := by
    intro t ht
    rw [plane2Higher_terms] at ht
    by_cases h : T = 0
    · simp only [h, if_true, List.mem_singleton] at ht
      subst t
      norm_num [armCarrierMode, zeta3Pi2PlaneArm, armModeRankMove, armModeMoveAt,
        TranslatedArmMode.moveOf]
    · rw [if_neg h] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;>
        norm_num [armCarrierMode, zeta3Pi2PlaneArm, armModeRankMove, armModeMoveAt,
          TranslatedArmMode.moveOf]

theorem plane3Higher_lattice (T : ℚ) : ArmCarrierLattice (zeta3Pi4PlaneArm T) where
  even := by norm_num [zeta3Pi4PlaneArm]
  suffix_eq := by norm_num [armCarrierMode, zeta3Pi4PlaneArm, armModeRankSuffix, armModeSuffixAt]
  move_eq := by
    intro t ht
    rw [plane3Terms] at ht
    by_cases h : T = 0
    · simp only [h, if_true, List.mem_singleton] at ht
      subst t
      norm_num [armCarrierMode, zeta3Pi4PlaneArm, armModeRankMove, armModeMoveAt,
        TranslatedArmMode.moveOf]
    · rw [if_neg h] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        norm_num [armCarrierMode, zeta3Pi4PlaneArm, armModeRankMove, armModeMoveAt,
          TranslatedArmMode.moveOf]

/- Port of affinePlane_degree's image/sup argument, retaining the original
   dependent Fin domain rather than trying to simplify its length by a list equality. -/
private theorem higherCarrier_degree_shape (D : TranslatedArmDesign) (h : D.Covers)
    (L : ArmCarrierLattice D) (offsets : Finset ℚ) (order : ℚ → ℕ)
    (hOffsets : (D.collectedTerms.map Prod.fst).toFinset = offsets)
    (hUpper : ∀ t ∈ D.collectedTerms, t.2.1 ≤ order t.1)
    (hAttain : ∀ s ∈ offsets, ∃ t ∈ D.collectedTerms, t.1 = s ∧ t.2.1 = order s) :
    (armRationalCarrier D h L).effectiveStepDegree = ∑ s ∈ offsets, order s := by
  classical
  let liftOffset (i : Fin D.collectedTerms.length) := (armCarrierTerm D i).1
  have hCard : (Finset.univ.image liftOffset) = (D.collectedTerms.map Prod.fst).toFinset := by
    ext s
    rw [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨armCarrierTerm D i, armCarrierTerm_mem D i, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp ht
      exact ⟨⟨i,hi⟩, Finset.mem_univ _, congrArg Prod.fst hEq⟩
  change (∑ s ∈ (Finset.univ.image liftOffset),
    (Finset.univ.filter fun i => liftOffset i = s).sup fun i => (armCarrierTerm D i).2.1) = _
  apply Finset.sum_congr (hCard.trans hOffsets)
  intro s hs
  have hs' : s ∈ offsets := hs
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    have he : liftOffset i = s := (Finset.mem_filter.mp hi).2
    simpa only [← he] using hUpper (armCarrierTerm D i) (armCarrierTerm_mem D i)
  · obtain ⟨t, ht, hts, hto⟩ := hAttain s hs'
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp ht
    let j : Fin D.collectedTerms.length := ⟨i,hi⟩
    have hj : armCarrierTerm D j = t := hEq
    have hm : j ∈ Finset.univ.filter (fun k => liftOffset k = s) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa only [liftOffset, hj] using hts⟩
    have hv := Finset.le_sup (f := fun k => (armCarrierTerm D k).2.1) hm
    simpa only [hj, hto] using hv

theorem zeta3Higher_degree :
    (armRationalCarrier zeta3TranslatedArm zeta3Higher_covers zeta3Higher_lattice).effectiveStepDegree = 2 := by
  rw [higherCarrier_degree_shape _ _ _ {1} (fun _ => 2)]
  · simp
  · simp [zeta3Higher_terms]
  · simp [zeta3Higher_terms]
  · simp [zeta3Higher_terms]

theorem plane2Higher_degree (T : ℚ) :
    (armRationalCarrier (zeta3Pi2PlaneArm T) (plane2Higher_covers T)
      (plane2Higher_lattice T)).effectiveStepDegree = if T = 0 then 2 else 3 := by
  classical
  by_cases h : T = 0
  · rw [higherCarrier_degree_shape _ _ _ {1} (fun _ => 2)]
    · simp [h]
    · simp [plane2Higher_terms, h]
    · simp [plane2Higher_terms, h]
    · simp [plane2Higher_terms, h]
  · rw [higherCarrier_degree_shape _ _ _ {1/2,1} (fun s => if s = 1 then 2 else 1)]
    · norm_num [h]
    · norm_num [plane2Higher_terms, h]
    · norm_num [plane2Higher_terms, h]
    · norm_num [plane2Higher_terms, h]

theorem plane3Higher_degree (T : ℚ) :
    (armRationalCarrier (zeta3Pi4PlaneArm T) (plane3Higher_covers T)
      (plane3Higher_lattice T)).effectiveStepDegree = 3 := by
  rw [higherCarrier_degree_shape _ _ _ {1} (fun _ => 3)]
  · simp
  · by_cases h : T = 0 <;> simp [plane3Terms, h]
  · by_cases h : T = 0 <;> simp [plane3Terms, h]
  · by_cases h : T = 0 <;> simp [plane3Terms, h]

noncomputable abbrev zeta3HigherCarrier : ClassDDesign :=
  armClassDCarrier zeta3TranslatedArm zeta3Higher_covers zeta3Higher_lattice
noncomputable abbrev plane2HigherCarrier (T : ℚ) : ClassDDesign :=
  armClassDCarrier (zeta3Pi2PlaneArm T) (plane2Higher_covers T) (plane2Higher_lattice T)
noncomputable abbrev plane3HigherCarrier (T : ℚ) : ClassDDesign :=
  armClassDCarrier (zeta3Pi4PlaneArm T) (plane3Higher_covers T) (plane3Higher_lattice T)

noncomputable def zeta3HigherCarrier_step : zeta3HigherCarrier.LownerStep :=
  armClassDCarrier_step _ _ _ (by rw [zeta3Higher_degree] <;> norm_num)
    (by rw [zeta3Higher_degree] <;> norm_num [zeta3TranslatedArm])
noncomputable def plane2HigherCarrier_step (T : ℚ) : (plane2HigherCarrier T).LownerStep :=
  armClassDCarrier_step _ _ _ (by rw [plane2Higher_degree]; split_ifs <;> norm_num)
    (by rw [plane2Higher_degree]; split_ifs <;> norm_num [zeta3Pi2PlaneArm])
noncomputable def plane3HigherCarrier_step (T : ℚ) : (plane3HigherCarrier T).LownerStep :=
  armClassDCarrier_step _ _ _ (by rw [plane3Higher_degree] <;> norm_num)
    (by rw [plane3Higher_degree] <;> norm_num [zeta3Pi4PlaneArm])

theorem zeta3HigherCarrier_nvWindow {μ a b : ℝ} (ha : 0 < a) (hab : a < b) :
    NVWindow zeta3HigherCarrier.familyOf zeta3HigherCarrier.nativeScale μ a b :=
  classD_nvWindow_of_lownerStep _ zeta3HigherCarrier_step ha hab

theorem plane2HigherCarrier_nvWindow (T : ℚ) {μ a b : ℝ} (ha : 0 < a) (hab : a < b) :
    NVWindow (plane2HigherCarrier T).familyOf (plane2HigherCarrier T).nativeScale μ a b :=
  classD_nvWindow_of_lownerStep _ (plane2HigherCarrier_step T) ha hab

theorem plane3HigherCarrier_nvWindow (T : ℚ) {μ a b : ℝ} (ha : 0 < a) (hab : a < b) :
    NVWindow (plane3HigherCarrier T).familyOf (plane3HigherCarrier T).nativeScale μ a b :=
  classD_nvWindow_of_lownerStep _ (plane3HigherCarrier_step T) ha hab

#print axioms zeta3HigherCarrier_step
#print axioms plane2HigherCarrier_step
#print axioms plane3HigherCarrier_step
#print axioms zeta3HigherCarrier_nvWindow
#print axioms plane2HigherCarrier_nvWindow
#print axioms plane3HigherCarrier_nvWindow
end CatalanCore.Uniform.ClassD
