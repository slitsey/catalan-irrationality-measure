module

public import CatalanCore.Uniform.Content.Generic.UR.ArmContent
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry
public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaLiveSupport

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

private theorem armIndexTerm_endpoints
    (lo hi : ℚ) (cuts : List LownerCutSource) (tests : List RootAtom)
    (i : LownerFormulaIndex) (hiMem : i ∈ lownerLiveIndices lo hi cuts tests)
    (debit : ℚ) (view : LownerCutGroups) (n : ℕ) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (t : GuardedAffineInterval) (ht : t ∈ lownerArmIndexTerms debit i view n heads sources) :
    lo ≤ t.lower ∧ t.upper ≤ hi := by
  obtain ⟨hValid, hlo, _, hhi⟩ := lownerLiveIndices_band_bounds lo hi cuts tests i hiMem
  unfold lownerArmIndexTerms at ht
  obtain ⟨hLower, hUpper⟩ := lownerWinningTerms_bounds i.band _ hValid t ht
  exact ⟨hlo.trans hLower, hUpper.trans hhi⟩

private theorem armSimpleTerm_endpoints (a : LownerArmClass) (X : ℚ)
    (hlo : 0 ≤ a.lowerEnd) (hLower : a.lowerEnd ≤ X) (hUpper : a.upperEnd ≤ X)
    (t : GuardedAffineInterval) (ht : t ∈ a.simpleTerms) :
    0 ≤ t.lower ∧ t.upper ≤ X := by
  unfold LownerArmClass.simpleTerms at ht
  dsimp only at ht
  rw [lownerArmIndicesTerms_eq_reference] at ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨le_rfl, hLower⟩
  · obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp ht
    have h := armIndexTerm_endpoints _ _ _ _ i hi _ _ _ _ _ t ht
    exact ⟨hlo.trans h.1, h.2.trans hUpper⟩

private theorem armHigherTerm_endpoints (a : LownerArmClass) (X : ℚ)
    (hlo : 0 ≤ a.lowerEnd) (hUpper : a.upperEnd ≤ X)
    (t : GuardedAffineInterval) (ht : t ∈ a.higherTerms) :
    0 ≤ t.lower ∧ t.upper ≤ X := by
  rw [a.higherTerms_eq_reference] at ht
  unfold LownerArmClass.higherTermsReference at ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨le_rfl, (min_le_right _ _).trans hUpper⟩
  · obtain ⟨⟨mask, indices⟩, hGroup, ht⟩ := List.mem_flatMap.mp ht
    dsimp only at ht
    split at ht
    · simp at ht
    · obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp ht
      have hiMem := lownerReachGroups_mem _ (mask, indices) i hGroup hi
      obtain ⟨hValid, hLow, _, hHigh⟩ := lownerLiveIndices_band_bounds _ _ _ _ i hiMem
      unfold lownerArmIndexTerms at ht
      obtain ⟨hLower, hUpper'⟩ := lownerWinningTerms_bounds i.band _ hValid t ht
      exact ⟨hlo.trans (hLow.trans hLower), hUpper'.trans (hHigh.trans hUpper)⟩

/-- The public counted arm uses the same physical prime window as the native entry law. -/
theorem arm_formula_support (D : TranslatedArmDesign) (hD : D.Covers) :
    ArmFormulaSupport D := by
  intro M hM u _ t ht
  have hMode := hD.2.2.2.2.2 M hM
  obtain ⟨hlo, _, hUpper⟩ := armModeClass_domain D M u hMode
  unfold armModeClassTerms at ht
  split at ht
  · exact armSimpleTerm_endpoints _ _ hlo.le (armModeClass_lowerEnd_le D M u hMode) hUpper t ht
  · exact armHigherTerm_endpoints _ _ hlo.le hUpper t ht

#print axioms arm_formula_support

end CatalanCore.Uniform.Content.Generic.UR
