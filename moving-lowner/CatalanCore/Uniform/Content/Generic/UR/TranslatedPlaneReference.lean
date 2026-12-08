module

public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeCompile
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import all CatalanCore.Uniform.Root.ClassD.ArmPlaneCoefficientScale

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open HOL MeasureTheory
open scoped BigOperators

/-! Proof-only real floor/width port of PIVOT-PROXY, Charge. It is never the
kernel evaluator. In particular no polynomial, solver, search fuel, sampled
chart or slope-specialized value occurs here. The finite geometric cuts use
the existing structural ordered insertion operation, rather than a new sort. -/

private noncomputable def puResidue (x a : ℝ) : ℝ := a - (⌊a / x⌋ : ℝ) * x

private noncomputable def puCells (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℝ) : List (ℝ × ℝ) := by
  classical
  let g : ℝ := armModeRankMove M 1
  let s : ℝ := armModeRankSuffix M
  let gh : ℝ := armModeRankMove M (1 / 2)
  let cuts := [0, x] ++ [g, g + 1, g + 1 + 2 * s].map (puResidue x) ++
    (if (1 / 2 : ℚ) ∈ D.shifts then [puResidue x (x / 2 + g - gh)] else [])
  let sorted := (cuts.foldr (List.orderedInsert (· < ·)) []).eraseDups
  exact sorted.zip sorted.tail

private noncomputable def puMid (I : ℝ × ℝ) : ℝ := (I.1 + I.2) / 2
private def puWidth (I : ℝ × ℝ) : ℝ := I.2 - I.1
private noncomputable def puCeil (y : ℝ) : ℕ := (⌈y⌉ : ℤ).toNat

private noncomputable def puRanges (M : TranslatedArmMode) (x : ℝ)
    (Q : ArmHigherPivotShape) (I : ℝ × ℝ) : List (ℕ × ℕ × ℕ) :=
  let g : ℝ := armModeRankMove M 1
  let s : ℝ := armModeRankSuffix M
  let y := puMid I
  let A := puCeil ((g - y) / x)
  let C := puCeil ((g + 1 - y) / x)
  let B := puCeil ((g + 1 + 2 * s - y) / x)
  let K := Q.principalPeriods
  let L := Q.alternatingPeriods
  let Z := K + L
  [(0, A, 2)] ++ (if L = 0 then [(K, C, 2)] else []) ++
    [(C, min K B, 1), (max C Z, B, 1), (B, K, 2), (max K B, Z, 1)]

private noncomputable def puCount (M : TranslatedArmMode) (x : ℝ)
    (Q : ArmHigherPivotShape) (I : ℝ × ℝ) : ℕ :=
  ((puRanges M x Q I).map fun r => r.2.2 * (r.2.1 - r.1)).sum

private noncomputable def puHas (M : TranslatedArmMode) (x : ℝ)
    (Q : ArmHigherPivotShape) (I : ℝ × ℝ) (j : ℕ) : Prop :=
  ∃ r ∈ puRanges M x Q I, r.1 ≤ j ∧ j < r.2.1

/-- The one occupied range of a solo cell has the displayed endpoint period;
the fixed six-range count replaces any enumeration of period labels. -/
private noncomputable def puSolo (M : TranslatedArmMode) (x : ℝ)
    (Q : ArmHigherPivotShape) (I : ℝ × ℝ) : Option ℕ := by
  classical
  let g : ℝ := armModeRankMove M 1
  let s : ℝ := armModeRankSuffix M
  let C := puCeil ((g + 1 - puMid I) / x)
  let B := puCeil ((g + 1 + 2 * s - puMid I) / x)
  let K := Q.principalPeriods
  let Z := K + Q.alternatingPeriods
  exact if puCount M x Q I = 1 then
    some (if Q.kind = ArmHigherPivotKind.degreeOne then (if C = 1 then 1 else 2)
      else if C < K then K - 1 else if B < Z then Z - 1 else Z)
    else none

private noncomputable def puMassWhere (cells : List (ℝ × ℝ))
    (P : (ℝ × ℝ) → Prop) : ℝ := by
  classical
  exact ((cells.filter (fun I => decide (P I))).map puWidth).sum

private noncomputable def puClosedCharge (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (x : ℝ) (Q : ArmHigherPivotShape) : ℝ := by
  classical
  let g : ℝ := armModeRankMove M 1
  let s : ℝ := armModeRankSuffix M
  let gh : ℝ := armModeRankMove M (1 / 2)
  let cells := puCells D M x
  let m := ((cells.map fun I => puWidth I * (puCount M x Q I : ℝ))).sum / 2
  let half := (1 / 2 : ℚ) ∈ D.shifts
  let seam := puResidue x (x / 2 + g - gh)
  let b : ℝ := if half then 1 else 0
  let periodB := fun I => puCeil ((g + 1 + 2 * s - puMid I) / x)
  let periodC := fun I => puCeil ((g + 1 - puMid I) / x)
  let P := if Q.kind = ArmHigherPivotKind.degreeOne then
    puMassWhere cells (fun I => g ≤ puMid I ∧ periodC I = 1 ∧ periodB I = 1)
    else 0
  let J := ((cells.filterMap (puSolo M x Q)) ++
    (if Q.kind = ArmHigherPivotKind.degreeOne then [1] else [])).eraseDups
  let delta := |s - x * (⌊s / x + 1 / 2⌋ : ℝ)|
  let gains := J.flatMap fun j =>
    let U := puMassWhere cells (fun I => puSolo M x Q I = some j)
    let U0 := puMassWhere cells (fun I => puSolo M x Q I = some j ∧ puMid I < seam)
    let U1 := puMassWhere cells (fun I => puSolo M x Q I = some j ∧ ¬ puMid I < seam)
    let N := puMassWhere cells (fun I => puCount M x Q I ≠ 1 ∧ puHas M x Q I j)
    let F := if Q.kind = ArmHigherPivotKind.degreeOne ∧ j = 1 then
      puMassWhere cells (fun I => periodB I ≤ 1) else 0
    let F' := if Q.kind = ArmHigherPivotKind.degreeOne ∧ j = 1 then
      puMassWhere cells (fun I => g ≤ puMid I ∧ periodB I = 1) else 0
    [U + F', 2 * U + N - m + F - b * U0, 2 * U + N - m + F - b * U1]
  let gain := gains.foldl max (delta + P)
  exact max 0 (((armHigherOrder D : ℝ) + 1) * (1 + s) - gain)

private noncomputable def puShapes (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℝ) : List ArmHigherPivotShape := by
  classical
  let H := armHigherOrder D
  let s : ℝ := armModeRankSuffix M
  let g : ℝ := armModeRankMove M 1
  let K := ⌊(g + 1) / x⌋₊ + 1
  let stop := ⌊(g + 1 + 2 * s) / x⌋₊ + 1
  exact if armHigherStructuredSupport D ∧ armHigherModeGuard D M ∧
      0 < x ∧ x ≤ (armHigherSupportEnd D M u : ℝ) then
    (if max (armHigherCountedLow D M : ℝ) (max (2 * s) (1 / 12)) < x then
      [⟨.principal, K, 0, 0⟩] ++
        (if H = 2 then [⟨.degreeOne, 2, 0, 1⟩] ++
          (if K < stop then [⟨.alternating, K, 2 * ((stop - K + 1) / 2), 0⟩] else [])
        else [])
      else []) ++
    (if H = 2 ∧ (1 / 2 : ℚ) ∈ D.shifts ∧
        armModeRankMove M (1 / 2) ≠ armModeRankMove M 1 ∧ s / 9 < x ∧ x < 2 * s then
      [⟨.folded, K, 2 * (⌊(2 * s) / x⌋₊ / 2), 0⟩] else [])
    else []

/-- Proof reference: the committed scalar envelope and the full closed-form
pivot charge, extended by the same real floor/width operations. The mixed
charge consumes the literal bit one; P1/P2 supply its general semantic bridge. -/
noncomputable def translatedPlaneModeReferenceDensity
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if 0 < x then
    (puShapes D M u x).foldl (fun a Q => max a (-puClosedCharge D M x Q))
      (armHigherDensity D M (u : ZMod (armConductor D)) x)
    else 0

noncomputable def translatedPlaneReferenceDensity
    (D : TranslatedArmDesign) (u : ℕ) (x : ℝ) : ℝ :=
  match D.modes with
  | [] => 0
  | M :: Ms => Ms.foldl
      (fun a N => min a (translatedPlaneModeReferenceDensity D N u x))
      (translatedPlaneModeReferenceDensity D M u x)

noncomputable def translatedPlaneReferenceValue (D : TranslatedArmDesign) : ℝ :=
  ((armConductor D).totient : ℝ)⁻¹ *
    ∑ u ∈ (Finset.range (armConductor D)).filter
        (fun u => Nat.Coprime u (armConductor D)),
      ∫ x in Set.Ioi (0 : ℝ), translatedPlaneReferenceDensity D u x

noncomputable def translatedPlaneTemplateValue
    (E : PointForm → ℕ → GExpr) (D : TranslatedArmDesign) : ℝ :=
  ((armConductor D).totient : ℝ)⁻¹ *
    ∑ u ∈ (Finset.range (armConductor D)).filter
        (fun u => Nat.Coprime u (armConductor D)),
      ∫ x in Set.Ioi (0 : ℝ), (E D.compile u).cont x

def planeIIExceptionalSlopes : Finset ℚ := {0}
def planeIIIExceptionalSlopes : Finset ℚ := ∅
def planeII_zeroDesign : TranslatedArmDesign := ClassD.zeta3Pi2PlaneArm 0

private theorem puClassTermsCongr {D E : TranslatedArmDesign} (h : ArmLeadingScale D E)
    (M : TranslatedArmMode) (u : ℕ) :
    armModeClassTerms E M u = armModeClassTerms D M u := by
  simp only [armModeClassTerms, if_neg h.higherE, if_neg h.higherD]
  exact armHigherTerms_scale (h.classScale M u)

private theorem puSupportEndCongr {D E : TranslatedArmDesign} (h : ArmLeadingScale D E)
    (M : TranslatedArmMode) (u : ℕ) :
    armHigherSupportEnd E M u = armHigherSupportEnd D M u := by
  simp only [armHigherSupportEnd, LownerArmClass.upperEnd, LownerArmClass.upper,
    (h.classScale M u).suffix, (h.classScale M u).heads]

private theorem puModeCongr {D E : TranslatedArmDesign} (h : ArmLeadingScale D E)
    (hOrder : armHigherOrder E = armHigherOrder D)
    (hSupport : armHigherStructuredSupport E ↔ armHigherStructuredSupport D)
    (M : TranslatedArmMode) (u : ℕ) (x : ℝ) :
    translatedPlaneModeReferenceDensity E M u x =
      translatedPlaneModeReferenceDensity D M u x := by
  classical
  have hc : armConductor E = armConductor D := by simp only [armConductor, h.shifts]
  have hVal : (u : ZMod (armConductor E)).val = (u : ZMod (armConductor D)).val :=
    congrArg (fun n : ℕ => (u : ZMod n).val) hc
  have hBase : armHigherDensity E M (u : ZMod (armConductor E)) x =
      armHigherDensity D M (u : ZMod (armConductor D)) x := by
    dsimp only [armHigherDensity, armModeDensity,
      armHigherEntryGuard, armHigherPolarGuard, armHigherImbalanceGuard, armHigherFoldGuard,
      armHigherModeGuard, armHigherCountedLow,
      armHigherEntry, armHigherPolar, armHigherImbalance, armHigherFold]
    simp only [hVal, puClassTermsCongr h, h.shifts, hOrder, hSupport, puSupportEndCongr h]
    congr! <;> first
      | exact Subsingleton.elim _ _
      | (funext a b; exact (ite_eq_ite _ a b).mpr trivial)
  have hShapes : puShapes E M u x = puShapes D M u x := by
    dsimp only [puShapes, armHigherModeGuard, armHigherCountedLow]
    simp only [hOrder, hSupport, h.shifts, puSupportEndCongr h]
    congr! <;> first
      | exact Subsingleton.elim _ _
      | (funext a b; exact (ite_eq_ite _ a b).mpr trivial)
  have hCharge (Q : ArmHigherPivotShape) : puClosedCharge E M x Q = puClosedCharge D M x Q := by
    simp only [puClosedCharge, puCells, h.shifts, hOrder]
  simp only [translatedPlaneModeReferenceDensity, hShapes, hCharge, hBase]

private theorem puDensityCongr {D E : TranslatedArmDesign} (h : ArmLeadingScale D E)
    (hOrder : armHigherOrder E = armHigherOrder D)
    (hSupport : armHigherStructuredSupport E ↔ armHigherStructuredSupport D)
    (u : ℕ) (x : ℝ) :
    translatedPlaneReferenceDensity E u x = translatedPlaneReferenceDensity D u x := by
  unfold translatedPlaneReferenceDensity
  rw [h.modes]
  have hm (M : TranslatedArmMode) := puModeCongr h hOrder hSupport M u x
  cases D.modes <;> simp only [hm]

private theorem puValueCongr {D E : TranslatedArmDesign} (h : ArmLeadingScale D E)
    (hOrder : armHigherOrder E = armHigherOrder D)
    (hSupport : armHigherStructuredSupport E ↔ armHigherStructuredSupport D) :
    translatedPlaneReferenceValue E = translatedPlaneReferenceValue D := by
  simp only [translatedPlaneReferenceValue, armConductor, h.shifts,
    puDensityCongr h hOrder hSupport]
  rfl

private theorem puPlaneIIOrder (T : ℚ) (hT : T ≠ 0) :
    armHigherOrder (ClassD.zeta3Pi2PlaneArm T) = 2 := by
  norm_num [armHigherOrder, ClassD.plane2Terms T hT]

private theorem puPlaneIIIOrder (T : ℚ) :
    armHigherOrder (ClassD.zeta3Pi4PlaneArm T) = 3 := by
  by_cases hT : T = 0 <;> norm_num [armHigherOrder, ClassD.plane3Terms, hT]

private theorem puPlaneIISupport (T : ℚ) (hT : T ≠ 0) :
    armHigherStructuredSupport (ClassD.zeta3Pi2PlaneArm T) := by
  norm_num [armHigherStructuredSupport, puPlaneIIOrder T hT, ClassD.plane2Terms T hT]

private theorem puPlaneIIISupport (T : ℚ) :
    armHigherStructuredSupport (ClassD.zeta3Pi4PlaneArm T) := by
  by_cases hT : T = 0 <;>
    norm_num [armHigherStructuredSupport, puPlaneIIIOrder, ClassD.plane3Terms, hT]

theorem zeta3Pi2Plane_reference_value_uniform (T : ℚ) (hT : T ≠ 0) :
    translatedPlaneReferenceValue (ClassD.zeta3Pi2PlaneArm T) =
      translatedPlaneReferenceValue (ClassD.zeta3Pi2PlaneArm 1) := by
  apply puValueCongr (ClassD.plane2Scale T hT)
  · rw [puPlaneIIOrder T hT, puPlaneIIOrder 1 one_ne_zero]
  · simp only [puPlaneIISupport T hT, puPlaneIISupport 1 one_ne_zero]

theorem zeta3Pi4Plane_reference_value_uniform (T : ℚ) :
    translatedPlaneReferenceValue (ClassD.zeta3Pi4PlaneArm T) =
      translatedPlaneReferenceValue (ClassD.zeta3Pi4PlaneArm 1) := by
  apply puValueCongr (ClassD.plane3Scale T)
  · rw [puPlaneIIIOrder T, puPlaneIIIOrder 1]
  · simp only [puPlaneIIISupport T, puPlaneIIISupport 1]

private theorem puTemplateValueEqReference
    (E : PointForm → ℕ → GExpr)
    (hRef : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ u < armConductor D, Nat.Coprime u (armConductor D) →
        (fun x : ℝ => (E D.compile u).cont x) =ᵐ[
          volume.restrict (Set.Ioi (0 : ℝ))] translatedPlaneReferenceDensity D u)
    (D : TranslatedArmDesign) (hD : D.Covers) :
    translatedPlaneTemplateValue E D = translatedPlaneReferenceValue D := by
  unfold translatedPlaneTemplateValue translatedPlaneReferenceValue
  apply congrArg (fun v : ℝ => ((armConductor D).totient : ℝ)⁻¹ * v)
  apply Finset.sum_congr rfl
  intro u hu
  have hm := Finset.mem_filter.mp hu
  exact integral_congr_ae (hRef D hD u (Finset.mem_range.mp hm.1) hm.2)

theorem zeta3Pi2Plane_template_value_uniform
    (E : PointForm → ℕ → GExpr)
    (hRef : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ u < armConductor D, Nat.Coprime u (armConductor D) →
        (fun x : ℝ => (E D.compile u).cont x) =ᵐ[
          volume.restrict (Set.Ioi (0 : ℝ))] translatedPlaneReferenceDensity D u)
    (T : ℚ) (hT : T ≠ 0) :
    translatedPlaneTemplateValue E (ClassD.zeta3Pi2PlaneArm T) =
      translatedPlaneTemplateValue E (ClassD.zeta3Pi2PlaneArm 1) := by
  rw [puTemplateValueEqReference E hRef _ (ClassD.plane2Covers T hT),
    puTemplateValueEqReference E hRef _ (ClassD.plane2Covers 1 one_ne_zero)]
  exact zeta3Pi2Plane_reference_value_uniform T hT

theorem zeta3Pi4Plane_template_value_uniform
    (E : PointForm → ℕ → GExpr)
    (hRef : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ u < armConductor D, Nat.Coprime u (armConductor D) →
        (fun x : ℝ => (E D.compile u).cont x) =ᵐ[
          volume.restrict (Set.Ioi (0 : ℝ))] translatedPlaneReferenceDensity D u)
    (T : ℚ) :
    translatedPlaneTemplateValue E (ClassD.zeta3Pi4PlaneArm T) =
      translatedPlaneTemplateValue E (ClassD.zeta3Pi4PlaneArm 1) := by
  rw [puTemplateValueEqReference E hRef _ (ClassD.plane3Covers T),
    puTemplateValueEqReference E hRef _ (ClassD.plane3Covers 1)]
  exact zeta3Pi4Plane_reference_value_uniform T

#print axioms zeta3Pi2Plane_reference_value_uniform
#print axioms zeta3Pi4Plane_reference_value_uniform
#print axioms zeta3Pi2Plane_template_value_uniform
#print axioms zeta3Pi4Plane_template_value_uniform


end CatalanCore.Uniform.Content.Generic.UR
