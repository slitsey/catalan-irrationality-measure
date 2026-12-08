module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
public import CatalanCore.Uniform.Content.Generic.UR.LownerReachedDepth

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL MeasureTheory

/-- Store each live index in its reached-mask group, retaining the order within a group. -/
private def insertReachGroup (index : LownerFormulaIndex) :
    List (List Bool × List LownerFormulaIndex) → List (List Bool × List LownerFormulaIndex)
  | [] => [(index.reached, [index])]
  | (mask, indices) :: rest =>
    if mask = index.reached then (mask, index :: indices) :: rest
    else (mask, indices) :: insertReachGroup index rest

def lownerReachGroups (indices : List LownerFormulaIndex) :
    List (List Bool × List LownerFormulaIndex) :=
  indices.foldr insertReachGroup []

private theorem insertReachGroup_mem (index : LownerFormulaIndex)
    (groups : List (List Bool × List LownerFormulaIndex)) (group : List Bool × List LownerFormulaIndex)
    (i : LownerFormulaIndex) (hg : group ∈ insertReachGroup index groups) (hi : i ∈ group.2) :
    i = index ∨ ∃ old ∈ groups, old.1 = group.1 ∧ i ∈ old.2 := by
  induction groups with
  | nil =>
    simp only [insertReachGroup, List.mem_singleton] at hg
    subst group
    exact Or.inl (List.mem_singleton.mp hi)
  | cons old groups ih =>
    rcases old with ⟨mask, indices⟩
    by_cases h : mask = index.reached
    · rw [insertReachGroup, if_pos h, List.mem_cons] at hg
      rcases hg with rfl | hg
      · rcases List.mem_cons.mp hi with hi | hi
        · exact Or.inl hi
        · exact Or.inr ⟨(mask, indices), List.mem_cons_self, rfl, hi⟩
      · exact Or.inr ⟨group, List.mem_cons_of_mem _ hg, rfl, hi⟩
    · rw [insertReachGroup, if_neg h, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact Or.inr ⟨(mask, indices), List.mem_cons_self, rfl, hi⟩
      · rcases ih hg with he | ⟨g, hm, he, hm'⟩
        · exact Or.inl he
        · exact Or.inr ⟨g, List.mem_cons_of_mem _ hm, he, hm'⟩

theorem lownerReachGroups_mem (indices : List LownerFormulaIndex)
    (group : List Bool × List LownerFormulaIndex) (i : LownerFormulaIndex)
    (hg : group ∈ lownerReachGroups indices) (hi : i ∈ group.2) : i ∈ indices := by
  induction indices generalizing group with
  | nil => simp [lownerReachGroups] at hg
  | cons j indices ih =>
    change group ∈ insertReachGroup j (lownerReachGroups indices) at hg
    rcases insertReachGroup_mem j _ group i hg hi with he | ⟨old, hm, _, hi⟩
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ (ih old hm hi)

/-- The signed guarded price for one higher-order arm, mode and prime class.
The early mask sees every reached head. The first digits see only its maximal reached order. -/
@[irreducible]
def LownerArmClass.higherTerms (a : LownerArmClass) : List GuardedAffineInterval :=
  let lo := a.lowerEnd
  let hi := a.upperEnd
  let n := a.periods
  let prefixes := a.prefixes
  let heads := a.heads.map fun h => (⟨h.label, h.phase, h.move⟩ : LownerPoleHead)
  let tests := heads.map fun head => head.reachTest a.upper
  let debit := fun h : ℕ => -((h : ℚ) + 1) * (1 + a.sigma)
  ⟨0, min lo hi, debit (lownerTermDepth a.terms), 0⟩ ::
    (lownerReachGroups (lownerLiveIndices lo hi a.cuts tests)).flatMap fun (mask, indices) =>
      let reached := lownerReachedLabels heads mask
      let depth := lownerReachedDepth a.terms reached
      if depth = 0 then []
      else
        let views := indices.map fun index =>
          { index with groups := lownerReachedCutView index.groups [0, 1] reached }
        let sources := lownerDepthPrefixes prefixes reached depth
        lownerArmIndicesTerms (debit depth) views n reached sources

/-- Read each grouped index separately. This is the proof reference for the shared read table. -/
def LownerArmClass.higherTermsReference (a : LownerArmClass) : List GuardedAffineInterval :=
  let lo := a.lowerEnd
  let hi := a.upperEnd
  let n := a.periods
  let prefixes := a.prefixes
  let heads := a.heads.map fun h => (⟨h.label, h.phase, h.move⟩ : LownerPoleHead)
  let tests := heads.map fun head => head.reachTest a.upper
  let debit := fun h : ℕ => -((h : ℚ) + 1) * (1 + a.sigma)
  ⟨0, min lo hi, debit (lownerTermDepth a.terms), 0⟩ ::
    (lownerReachGroups (lownerLiveIndices lo hi a.cuts tests)).flatMap fun (mask, indices) =>
      let reached := lownerReachedLabels heads mask
      let depth := lownerReachedDepth a.terms reached
      if depth = 0 then []
      else indices.flatMap fun index =>
        let view := lownerReachedCutView index.groups [0, 1] reached
        let projected := { index with groups := view }
        lownerArmIndexTerms (debit depth) projected view n reached
          (lownerDepthPrefixes prefixes reached depth)

theorem LownerArmClass.higherTerms_eq_reference (a : LownerArmClass) :
    a.higherTerms = a.higherTermsReference := by
  simp only [higherTerms, higherTermsReference, lownerArmIndicesTerms_eq_reference, List.flatMap_map]

/-- The signed unit average in common-rank coordinates for one declared mode. -/
@[irreducible]
def translatedArmHigherModeTerms (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    List GuardedAffineInterval :=
  lownerArmUnitAverage (lownerArmUnits D.shifts) (fun u => (lownerArmClass D M u).higherTerms)

/-- Theorem A for the higher-order mode. The density and value use the same emitted terms. -/
theorem translatedArmHigherMode_integrable_eval (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    let terms := translatedArmHigherModeTerms D M
    Integrable (guardedAffineDensity .direct terms) ∧
      (∫ x : ℝ, guardedAffineDensity .direct terms x) = (guardedAffineValue .direct terms : ℝ) :=
  guardedAffine_integrable_eval .direct _ (by simp)

#print axioms translatedArmHigherMode_integrable_eval
#print axioms LownerArmClass.higherTerms_eq_reference

end CatalanCore.Uniform.Content.Generic.UR
