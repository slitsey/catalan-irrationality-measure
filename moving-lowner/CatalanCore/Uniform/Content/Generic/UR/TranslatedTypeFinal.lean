module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxyClosed
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateComparison
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateCertificates
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxy
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedType
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedArmLawFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentLaw
public import CatalanCore.Uniform.Content.Generic.UR.ArmFormulaSupport
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaSupport
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprContent
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprNativeRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassWeightedRead
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateComparison
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL
/- Proof source: archived TranslatedTypeFinal finalCounted_beyond and
   translatedModeScore_beyond. Only these proof lemmas are reused, with the
   public statement unchanged; no archived evaluated definition is imported. -/
private theorem finalCounted_beyond (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ) (x : ℚ)
    (hx : (armModePrimeEnd D M:ℚ)<x) :
    armModeDensity D M (u:ZMod (armConductor D)) (x:ℝ)=0 := by
  classical
  let v := (u:ZMod (armConductor D)).val
  have hMode := hD.2.2.2.2.2 M hM
  obtain ⟨hlo,_,hhi⟩ := armModeClass_domain D M v hMode
  have ht : ∀ t∈armModeClassTerms D M v, t.upper≤(armModePrimeEnd D M:ℚ) := by
    intro t ht
    unfold armModeClassTerms at ht
    split at ht
    · exact (armSimpleTerm_endpoints _ _ hlo.le (armModeClass_lowerEnd_le D M v hMode) hhi t ht).2
    · exact (armHigherTerm_endpoints _ _ hlo.le hhi t ht).2
  change ((armModeClassTerms D M v).map (fun t => t.density .direct (x:ℝ))).sum=0
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨t,htm,rfl⟩ := List.mem_map.mp hy
  have htx : (t.upper:ℝ)<(x:ℝ) := by exact_mod_cast (ht t htm).trans_lt hx
  have hn : ¬ ((t.lower:ℝ)<(x:ℝ) ∧ (x:ℝ)<(t.upper:ℝ)) := by
    rintro ⟨_,h⟩; exact (not_lt_of_ge htx.le) h
  simp [GuardedAffineInterval.density,GuardedCoordinate.physicalWindow,Set.indicator,Set.mem_Ioo,
    not_lt_of_ge ((ht t htm).trans hx.le)]

/-- The v3 score vanishes beyond the mode's own prime window, independently of Family. -/
theorem translatedModeScore_beyond (Family : TranslatedPivotFamily)
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (u : ℕ) (x : ℚ) (hx : (armModePrimeEnd D M:ℚ)<x) :
    translatedModeScoreFormula Family D M u x=0 := by
  classical
  have hMode := hD.2.2.2.2.2 M hM
  have hEnd (v : ℕ) : ¬ x≤armHigherSupportEnd D M v := by
    exact not_le_of_gt ((armModeClass_domain D M v hMode).2.2.trans_lt hx)
  have hEndR (v : ℕ) : ¬ (x:ℝ)≤(armHigherSupportEnd D M v:ℝ) := by
    intro h; exact hEnd v (Rat.cast_le.mp h)
  have hP (v : ℕ) : ¬ armHigherPolarGuard D M v (x:ℝ) := fun h => hEndR v h.2.2.2
  have hE (v : ℕ) : ¬ armHigherEntryGuard D M v (x:ℝ) := fun h => hEndR v h.2.2.2.2
  have hpiv : armHigherPivots D M u x=[] := by simp [armHigherPivots,hEnd u]
  have hU : ¬armHigherUnitGuard D M u x := fun h => hEnd u h.2.2.2.2.1
  simp only [translatedModeScoreFormula,hpiv,List.foldl_nil]
  unfold translatedUnitSeed
  rw [if_neg hU]
  simp [armHigherDensity,finalCounted_beyond D hD M hM u x hx,hE,hP,
    armHigherImbalanceGuard,armHigherFoldGuard]


#print axioms translatedModeScore_beyond

private noncomputable def closedType_of_cont
    (Family : TranslatedPivotFamily)
    (hFamilyFeasible : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (u : ℕ), u ∈ lownerArmUnits D.shifts →
      ∀ (x : ℚ) (Q : ArmHigherPivotShape), Q ∈ armHigherPivots D M u x →
      armHigherPivotAdmitted D M u x Q →
      ∀ v ∈ Family D M u x Q, armHigherFeasible D M u x Q v.1 v.2)
    (hCont : ClosedModeContIdentity Family) :
    ConstructionType GExpr.tailEmit translatedLaw :=
  translatedType_of_template Family translatedClosedTemplate
    translatedArm_content_law translatedUnitAssignment_law hFamilyFeasible
    (closedTemplate_disc_of_cont Family hCont)
    (translatedModeScore_beyond Family)
    translatedClosedTemplate_wfCore translatedClosedTemplate_tail_ok

#print axioms closedType_of_cont

noncomputable def translatedType_of_closed
    (Family : TranslatedPivotFamily)
    (hFamilyFeasible : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (u : ℕ), u ∈ lownerArmUnits D.shifts →
      ∀ (x : ℚ) (Q : ArmHigherPivotShape), Q ∈ armHigherPivots D M u x →
      armHigherPivotAdmitted D M u x Q →
      ∀ v ∈ Family D M u x Q, armHigherFeasible D M u x Q v.1 v.2)
    (hPivot : TranslatedClosedPivotIdentity Family) :
    ConstructionType GExpr.tailEmit translatedLaw :=
  translatedType_of_template Family translatedClosedTemplate
    translatedArm_content_law translatedUnitAssignment_law hFamilyFeasible
    (translatedClosedTemplate_disc Family hPivot)
    (translatedModeScore_beyond Family)
    translatedClosedTemplate_wfCore translatedClosedTemplate_tail_ok

#print axioms translatedType_of_closed

noncomputable def translatedType : ConstructionType GExpr.tailEmit translatedLaw :=
  translatedType_of_closed armHigherPivotProxy armHigherPivotProxy_feasible armHigherPivotProxy_closed_identity

#print axioms translatedType

end CatalanCore.Uniform.Content.Generic.UR
