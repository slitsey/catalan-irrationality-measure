module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmSorted
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmIndexValueParts

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- Reduce the number of consecutive indices per declaration as a cubic group's
    remaining suffix gets shorter. The width is computed from the live list length. -/
private def taperedWidth (remaining : ℕ) : ℕ :=
  max 1 ((316 * remaining - 100) / 1000)

private def collectTaperedSlices {α : Type} : List α → ℕ → ℕ → List α → List (List α)
  | [], _, _, rev => [rev.reverse]
  | i :: indices, remaining, 0, rev =>
    rev.reverse :: collectTaperedSlices indices (remaining - 1) (taperedWidth remaining - 1) [i]
  | i :: indices, remaining, room + 1, rev =>
    collectTaperedSlices indices (remaining - 1) room (i :: rev)

private theorem collectTaperedSlices_flatten {α : Type} (indices : List α)
    (remaining room : ℕ) (rev : List α) :
    (collectTaperedSlices indices remaining room rev).flatten = rev.reverse ++ indices := by
  induction indices generalizing remaining room rev with
  | nil => simp [collectTaperedSlices]
  | cons i indices ih =>
    cases room <;> simp [collectTaperedSlices, ih, List.append_assoc]

private def taperedIndexSlices {α : Type} : List α → List (List α)
  | [] => []
  | i :: indices =>
    let remaining := indices.length
    collectTaperedSlices indices remaining (taperedWidth (remaining + 1) - 1) [i]

private theorem taperedIndexSlices_flatten {α : Type} (is : List α) :
    (taperedIndexSlices is).flatten = is := by
  cases is <;> simp [taperedIndexSlices, collectTaperedSlices_flatten]

private theorem sortedIndexParts_eq (parts : List (List LownerFormulaIndex))
    (debit : ℚ) (n : ℕ) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    parts.flatMap (fun is => lownerArmIndicesTermsSorted debit is n heads sources) =
      lownerArmIndicesTerms debit parts.flatten n heads sources := by
  induction parts with
  | nil => simp only [List.flatMap_nil, List.flatten_nil, lownerArmIndicesTerms_eq_reference]
  | cons part parts ih =>
    rw [List.flatMap_cons, lownerArmIndicesTermsSorted_eq_current,
      List.flatten_cons, lownerArmIndicesTerms_append, ih]

private def simpleIndexWidth (periods : ℕ) : ℕ :=
  if 13 ≤ periods then 12 else if periods = 10 then 32 else 36

/-- Descriptor-computed sorted value leaves for a simple arm. The first leaf is its degree debit. -/
def LownerArmClass.sortedSimpleValueParts (a : LownerArmClass) (slice : Bool) :
    List (List GuardedAffineInterval) :=
  let lo := a.lowerEnd
  let hi := a.upperEnd
  let debit := -2 * (1 + a.sigma)
  let indices := lownerLiveIndices lo hi a.cuts []
  let parts := if slice then lownerFixedIndexSlices (simpleIndexWidth a.periods) indices else [indices]
  [⟨0, lo, debit, 0⟩] :: parts.map fun is =>
    lownerArmIndicesTermsSorted debit is a.periods (a.heads.map LownerArmHead.label) a.prefixes

theorem LownerArmClass.sortedSimpleValueParts_flatten (a : LownerArmClass) (slice : Bool) :
    (a.sortedSimpleValueParts slice).flatten = a.simpleTerms := by
  rw [List.flatten_eq_flatMap]
  simp only [sortedSimpleValueParts, simpleTerms, List.flatMap_cons, id_eq, List.flatMap_map,
    Function.comp_def, sortedIndexParts_eq, List.singleton_append]
  cases slice <;> simp only [Bool.false_eq_true, if_false, if_true, lownerFixedIndexSlices_flatten,
    List.flatten_singleton]

/-- Full sorted unit price for the simple branch. -/
def LownerArmClass.sortedSimpleTerms (a : LownerArmClass) : List GuardedAffineInterval :=
  (a.sortedSimpleValueParts false).flatten

theorem LownerArmClass.sortedSimpleTerms_eq (a : LownerArmClass) :
    a.sortedSimpleTerms = a.simpleTerms :=
  a.sortedSimpleValueParts_flatten false

/-- Sorted value leaves of a higher unit, sliced inside the original reached groups. -/
def LownerArmClass.sortedHigherValueParts (a : LownerArmClass) :
    List (List GuardedAffineInterval) :=
  let lo := a.lowerEnd
  let hi := a.upperEnd
  let n := a.periods
  let prefixes := a.prefixes
  let heads := a.heads.map fun h => (⟨h.label, h.phase, h.move⟩ : LownerPoleHead)
  let tests := heads.map fun head => head.reachTest a.upper
  let debit := fun h : ℕ => -((h : ℚ) + 1) * (1 + a.sigma)
  let width := if heads.length = 1 then 44 else 32
  [⟨0, min lo hi, debit (lownerTermDepth a.terms), 0⟩] ::
    (lownerReachGroups (lownerLiveIndices lo hi a.cuts tests)).flatMap fun (mask, indices) =>
      let reached := lownerReachedLabels heads mask
      let depth := lownerReachedDepth a.terms reached
      if depth = 0 then []
      else
        let views := indices.map fun index =>
          { index with groups := lownerReachedCutView index.groups [0, 1] reached }
        let sources := lownerDepthPrefixes prefixes reached depth
        let parts := if 3 ≤ depth then taperedIndexSlices views else lownerFixedIndexSlices width views
        parts.map fun is => lownerArmIndicesTermsSorted (debit depth) is n reached sources

theorem LownerArmClass.sortedHigherValueParts_flatten (a : LownerArmClass) :
    a.sortedHigherValueParts.flatten = a.higherTerms := by
  rw [List.flatten_eq_flatMap]
  simp only [sortedHigherValueParts, higherTerms, List.flatMap_cons, id_eq,
    List.singleton_append, List.flatMap_assoc]
  congr 1
  apply List.flatMap_congr
  rintro ⟨mask, indices⟩ _
  split
  · rfl
  · simp only [List.flatMap_map, Function.comp_def, id_eq, sortedIndexParts_eq]
    split <;> simp only [taperedIndexSlices_flatten, lownerFixedIndexSlices_flatten]

#print axioms LownerArmClass.sortedSimpleValueParts_flatten
#print axioms LownerArmClass.sortedSimpleTerms_eq
#print axioms LownerArmClass.sortedHigherValueParts_flatten

end CatalanCore.Uniform.Content.Generic.UR
