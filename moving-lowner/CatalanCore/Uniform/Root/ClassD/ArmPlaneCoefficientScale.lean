module

public import CatalanCore.Uniform.Content.Generic.UR.ArmCoefficientScale
public import CatalanCore.Uniform.Root.ClassD.Descriptors

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.ClassD

open Content.Generic.HOL Content.Generic.UR

private theorem plane2Terms (T : ℚ) (hT : T ≠ 0) :
    (zeta3Pi2PlaneArm T).collectedTerms = [(1/2,1,-T),(1,1,T),(1,2,-1)] := by
  norm_num [zeta3Pi2PlaneArm, TranslatedArmDesign.collectedTerms, TranslatedArmDesign.toCauchy,
    CauchyScheme.netCoeff, List.eraseDups_cons, hT]

private theorem plane3Terms (T : ℚ) :
    (zeta3Pi4PlaneArm T).collectedTerms =
      if T = 0 then [(1,3,2)] else [(1,2,-T),(1,3,2)] := by
  by_cases h : T = 0 <;>
    norm_num [zeta3Pi4PlaneArm, TranslatedArmDesign.collectedTerms, TranslatedArmDesign.toCauchy,
      CauchyScheme.netCoeff, List.eraseDups_cons, h]

private theorem plane2Shifts (T : ℚ) (hT : T ≠ 0) :
    (zeta3Pi2PlaneArm T).shifts = [1/2,1] := by
  rw [TranslatedArmDesign.shifts, plane2Terms T hT]
  norm_num [List.eraseDups_cons]

private theorem plane3Shifts (T : ℚ) : (zeta3Pi4PlaneArm T).shifts = [1] := by
  rw [TranslatedArmDesign.shifts, plane3Terms]
  split <;> rfl

private theorem plane2Covers (T : ℚ) (hT : T ≠ 0) : (zeta3Pi2PlaneArm T).Covers := by
  unfold TranslatedArmDesign.Covers
  rw [plane2Terms T hT, plane2Shifts T hT]
  norm_num [zeta3Pi2PlaneArm, TranslatedArmMode.Covers]

private theorem plane3Covers (T : ℚ) : (zeta3Pi4PlaneArm T).Covers := by
  unfold TranslatedArmDesign.Covers
  rw [plane3Terms, plane3Shifts]
  by_cases h : T = 0 <;> norm_num [zeta3Pi4PlaneArm, TranslatedArmMode.Covers, h]

private def phase (s : ℚ) (u : ℕ) : ℚ := (lownerLambdaPoleIndex s u : ℚ) / s.den

private theorem plane2ClassTerms (T : ℚ) (hT : T ≠ 0) (M : TranslatedArmMode) (u : ℕ) :
    (lownerArmClass (zeta3Pi2PlaneArm T) M u).terms =
      [⟨2,phase (1/2) u,1,-T⟩,⟨3,phase 1 u,1,T⟩,⟨3,phase 1 u,2,-1⟩] := by
  rw [lownerArmClass, plane2Shifts T hT, plane2Terms T hT]
  have hne : (1 / 2 : ℚ) ≠ 1 := by norm_num
  have hlookup : ((1 / 2 : ℚ) == 1) = false := by
    cases h : ((1 / 2 : ℚ) == 1) with
    | false => rfl
    | true => exact (hne (beq_iff_eq.mp h)).elim
  norm_num [List.zipIdx_cons, List.filterMap_cons, List.find?_cons, phase, hlookup]

private theorem plane3ClassTerms (T : ℚ) (M : TranslatedArmMode) (u : ℕ) :
    (lownerArmClass (zeta3Pi4PlaneArm T) M u).terms =
      if T = 0 then [⟨2,phase 1 u,3,2⟩]
      else [⟨2,phase 1 u,2,-T⟩,⟨2,phase 1 u,3,2⟩] := by
  rw [lownerArmClass, plane3Shifts, plane3Terms]
  split <;> rfl

private theorem classGeometry_eq {D E : TranslatedArmDesign} (h : E.shifts = D.shifts)
    (M : TranslatedArmMode) (u : ℕ) :
    (lownerArmClass E M u).sigma = (lownerArmClass D M u).sigma ∧
    (lownerArmClass E M u).heads = (lownerArmClass D M u).heads := by
  simp [lownerArmClass, h]

private theorem plane2Scale (T : ℚ) (hT : T ≠ 0) :
    ArmLeadingScale (zeta3Pi2PlaneArm 1) (zeta3Pi2PlaneArm T) := by
  have hs := (plane2Shifts T hT).trans (plane2Shifts 1 one_ne_zero).symm
  refine ⟨rfl, hs, by simp [plane2Terms 1 one_ne_zero], by simp [plane2Terms T hT], ?_⟩
  intro M u
  obtain ⟨hσ, hHead⟩ := classGeometry_eq hs M u
  refine ⟨hσ, hHead, ?_, ?_, ?_⟩
  · rw [plane2ClassTerms T hT, plane2ClassTerms 1 one_ne_zero]
    rfl
  · intro reached
    rw [plane2ClassTerms T hT, plane2ClassTerms 1 one_ne_zero]
    by_cases h2 : 2 ∈ reached <;> by_cases h3 : 3 ∈ reached <;>
      simp [lownerReachedDepth, lownerTermDepth, h2, h3]
  · intro reached
    rw [plane2ClassTerms T hT, plane2ClassTerms 1 one_ne_zero]
    by_cases h3 : 3 ∈ reached
    · refine ⟨1, one_ne_zero, ?_⟩
      by_cases h2 : 2 ∈ reached <;>
        simp [lownerReachedDepth, lownerTermDepth, armLeadingClassTerms, armScaleHurwitzTerm, h2, h3]
    · refine ⟨T, hT, ?_⟩
      by_cases h2 : 2 ∈ reached <;>
        simp [lownerReachedDepth, lownerTermDepth, armLeadingClassTerms, armScaleHurwitzTerm, h2, h3]

private theorem plane3Scale (T : ℚ) :
    ArmLeadingScale (zeta3Pi4PlaneArm 1) (zeta3Pi4PlaneArm T) := by
  have hs := (plane3Shifts T).trans (plane3Shifts 1).symm
  refine ⟨rfl, hs, by simp [plane3Terms], ?_, ?_⟩
  · by_cases h : T = 0 <;> simp [plane3Terms, h]
  intro M u
  obtain ⟨hσ, hHead⟩ := classGeometry_eq hs M u
  refine ⟨hσ, hHead, ?_, ?_, ?_⟩
  · rw [plane3ClassTerms T, plane3ClassTerms 1]
    by_cases h : T = 0 <;> simp [lownerTermDepth, h]
  · intro reached
    rw [plane3ClassTerms T, plane3ClassTerms 1]
    by_cases h : T = 0 <;> by_cases h2 : 2 ∈ reached <;>
      simp [lownerReachedDepth, lownerTermDepth, h, h2]
  · intro reached
    rw [plane3ClassTerms T, plane3ClassTerms 1]
    refine ⟨1, one_ne_zero, ?_⟩
    by_cases h : T = 0 <;> by_cases h2 : 2 ∈ reached <;>
      simp [lownerReachedDepth, lownerTermDepth, armLeadingClassTerms, armScaleHurwitzTerm, h, h2]

/-- The opened mixed Plane II leading-block specialization, as in
`MOVING-OPENED-JOINT-ZETA3-PLANE2-MEASURE.md`. -/
theorem armLambdaFormula_zeta3Pi2_slope (T : ℚ) (hT : T ≠ 0) :
    armLambdaFormula (zeta3Pi2PlaneArm T) = armLambdaFormula (zeta3Pi2PlaneArm 1) :=
  armLambdaFormula_eq_of_leadingScale (plane2Covers 1 one_ne_zero) (plane2Covers T hT) (plane2Scale T hT)

/-- Plane III retains the unscaled cubic leading term, including at the
pure fourth-power axis. See `MOVING-ZETA3-PLANE3-MEASURE.md`. -/
theorem armLambdaFormula_zeta3Pi4_slope (T : ℚ) :
    armLambdaFormula (zeta3Pi4PlaneArm T) = armLambdaFormula (zeta3Pi4PlaneArm 1) :=
  armLambdaFormula_eq_of_leadingScale (plane3Covers 1) (plane3Covers T) (plane3Scale T)

#print axioms armLambdaFormula_zeta3Pi2_slope
#print axioms armLambdaFormula_zeta3Pi4_slope

end CatalanCore.Uniform.ClassD
