module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmFormula

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

private def collectIndexSlices {α : Type} (width : ℕ) :
    List α → ℕ → List α → List (List α)
  | [], _, rev => [rev.reverse]
  | i :: indices, 0, rev =>
    rev.reverse :: collectIndexSlices width indices (width - 1) [i]
  | i :: indices, room + 1, rev => collectIndexSlices width indices room (i :: rev)

private theorem collectIndexSlices_flatten {α : Type} (width : ℕ) (indices : List α)
    (room : ℕ) (rev : List α) :
    (collectIndexSlices width indices room rev).flatten = rev.reverse ++ indices := by
  induction indices generalizing room rev with
  | nil => simp [collectIndexSlices]
  | cons i indices ih =>
    cases room <;> simp [collectIndexSlices, ih, List.append_assoc]

/-- Slice the descriptor's actual ordered index list at a fixed maximum width. -/
def lownerFixedIndexSlices {α : Type} (width : ℕ) : List α → List (List α)
  | [] => []
  | i :: indices => collectIndexSlices width indices (width - 1) [i]

theorem lownerFixedIndexSlices_flatten {α : Type} (width : ℕ) (indices : List α) :
    (lownerFixedIndexSlices width indices).flatten = indices := by
  cases indices <;> simp [lownerFixedIndexSlices, collectIndexSlices_flatten]

theorem lownerArmIndicesTerms_append (debit : ℚ) (a b : List LownerFormulaIndex)
    (n : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    lownerArmIndicesTerms debit (a ++ b) n heads sources =
      lownerArmIndicesTerms debit a n heads sources ++
      lownerArmIndicesTerms debit b n heads sources := by
  simp only [lownerArmIndicesTerms_eq_reference, List.flatMap_append]

private theorem lownerIndexParts_terms (parts : List (List LownerFormulaIndex))
    (debit : ℚ) (n : ℕ) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    parts.flatMap (fun part => lownerArmIndicesTerms debit part n heads sources) =
      lownerArmIndicesTerms debit parts.flatten n heads sources := by
  induction parts with
  | nil => simp [lownerArmIndicesTerms_eq_reference]
  | cons part parts ih =>
    rw [List.flatMap_cons, List.flatten_cons, lownerArmIndicesTerms_append, ih]

private theorem lownerFixedIndexSlices_terms (width : ℕ) (indices : List LownerFormulaIndex)
    (debit : ℚ) (n : ℕ) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    (lownerFixedIndexSlices width indices).flatMap
        (fun part => lownerArmIndicesTerms debit part n heads sources) =
      lownerArmIndicesTerms debit indices n heads sources := by
  rw [lownerIndexParts_terms, lownerFixedIndexSlices_flatten]

/-- Independent value leaves of a simple unit, with the prefix debit first. -/
def LownerArmClass.simpleValueParts (a : LownerArmClass) : List (List GuardedAffineInterval) :=
  let lo := a.lowerEnd
  let hi := a.upperEnd
  let debit := -2 * (1 + a.sigma)
  let indices := lownerLiveIndices lo hi a.cuts []
  [⟨0, lo, debit, 0⟩] :: (lownerFixedIndexSlices 36 indices).map fun part =>
    lownerArmIndicesTerms debit part a.periods (a.heads.map LownerArmHead.label) a.prefixes

theorem LownerArmClass.simpleValueParts_flatten (a : LownerArmClass) :
    a.simpleValueParts.flatten = a.simpleTerms := by
  rw [List.flatten_eq_flatMap]
  simp only [simpleValueParts, simpleTerms, List.flatMap_cons, id_eq,
    List.flatMap_map, Function.comp_def, lownerFixedIndexSlices_terms, List.singleton_append]

/-- Independent value leaves in reached-group order. Each keeps the whole window list of its indices. -/
def LownerArmClass.higherValueParts (a : LownerArmClass) : List (List GuardedAffineInterval) :=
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
        (lownerFixedIndexSlices width views).map
          fun part => lownerArmIndicesTerms (debit depth) part n reached sources

theorem LownerArmClass.higherValueParts_flatten (a : LownerArmClass) :
    a.higherValueParts.flatten = a.higherTerms := by
  rw [List.flatten_eq_flatMap]
  simp only [higherValueParts, higherTerms, List.flatMap_cons, id_eq,
    List.singleton_append, List.flatMap_assoc]
  congr 1
  apply List.flatMap_congr
  rintro ⟨mask, indices⟩ _
  split
  · rfl
  · simp only [List.flatMap_map, Function.comp_def, id_eq, lownerFixedIndexSlices_terms]

theorem guardedDirectValue_flatten (pieces : List (List GuardedAffineInterval)) :
    guardedAffineValue .direct pieces.flatten =
      (pieces.map (guardedAffineValue .direct)).sum := by
  induction pieces with
  | nil => rfl
  | cons pieces rest ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons, ← ih, guardedAffineValue,
      List.map_append, List.sum_append]

theorem guardedDirectValue_flatten_of_leaves (pieces : List (List GuardedAffineInterval))
    (rates : List ℚ) (hLength : pieces.length = rates.length)
    (hRates : ∀ i : Fin rates.length,
      guardedAffineValue .direct ((pieces[i.val]?).getD []) = rates[i.val]) :
    guardedAffineValue .direct pieces.flatten = rates.sum := by
  rw [guardedDirectValue_flatten]
  congr 1
  apply List.ext_getElem
  · simpa only [List.length_map] using hLength
  · intro i hp hr
    have h := hRates ⟨i, hr⟩
    have hp' : i < pieces.length := by simpa only [List.length_map] using hp
    simpa only [List.getElem_map, List.getElem?_eq_getElem hp', Option.getD_some] using h

#print axioms lownerArmIndicesTerms_append
#print axioms LownerArmClass.simpleValueParts_flatten
#print axioms LownerArmClass.higherValueParts_flatten
#print axioms guardedDirectValue_flatten_of_leaves

end CatalanCore.Uniform.Content.Generic.UR
