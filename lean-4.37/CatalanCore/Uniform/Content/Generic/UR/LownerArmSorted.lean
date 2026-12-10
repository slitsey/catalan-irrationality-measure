module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmWindowSort
import CatalanCore.Linalg.PackedMatrix

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

private def lownerForceOffsets {β : Type} : List ℤ → (List ℤ → β) → β
  | [], next => next []
  | offset :: offsets, next =>
    match offset with
    | .ofNat n => CatalanCore.Linalg.PackedMatrix.forceNat n fun m =>
        lownerForceOffsets offsets fun tail => next (.ofNat m :: tail)
    | .negSucc n => CatalanCore.Linalg.PackedMatrix.forceNat n fun m =>
        lownerForceOffsets offsets fun tail => next (.negSucc m :: tail)

private theorem lownerForceOffsets_eq {β : Type} (offsets : List ℤ) (next : List ℤ → β) :
    lownerForceOffsets offsets next = next offsets := by
  induction offsets generalizing next with
  | nil => rfl
  | cons offset offsets ih =>
    cases offset <;> simp only [lownerForceOffsets, CatalanCore.Linalg.PackedMatrix.forceNat_eq, ih]

private def lownerForceReadKey {β : Type} (key : LownerArmReadKey)
    (next : LownerArmReadKey → β) : β :=
  CatalanCore.Linalg.PackedMatrix.forceNat key.lower fun lo =>
    CatalanCore.Linalg.PackedMatrix.forceNat key.upper fun hi =>
      CatalanCore.Linalg.PackedMatrix.forceNat key.earlyStop fun early =>
        lownerForceOffsets key.offsets fun offsets => next ⟨lo, hi, offsets, early⟩

private theorem lownerForceReadKey_eq {β : Type} (key : LownerArmReadKey)
    (next : LownerArmReadKey → β) : lownerForceReadKey key next = next key := by
  cases key
  simp only [lownerForceReadKey, CatalanCore.Linalg.PackedMatrix.forceNat_eq, lownerForceOffsets_eq]

private def lownerReadKeyCompare (a b : LownerArmReadKey) : Ordering :=
  match compare a.lower b.lower with
  | .eq =>
    match compare a.upper b.upper with
    | .eq =>
      match compare a.earlyStop b.earlyStop with
      | .eq => List.compareLex compare a.offsets b.offsets
      | order => order
    | order => order
  | order => order

private def lownerReadKeyLE (a b : LownerArmReadKey) : Bool :=
  lownerReadKeyCompare a b != Ordering.gt

private def lownerIndexedWindows (indices : List LownerFormulaIndex) :
    List (LownerFormulaIndex × LownerFormulaWindow) :=
  indices.flatMap fun i => i.groups.windows.map fun w => (i, w)

private def lownerWithKeyedWindows {β : Type}
    (key : LownerFormulaIndex → LownerFormulaWindow → LownerArmReadKey) :
    List (LownerFormulaIndex × LownerFormulaWindow) →
      (List (LownerArmReadKey × LownerFormulaWindow) → β) → β
  | [], next => next []
  | (i, w) :: tail, next => lownerForceReadKey (key i w) fun k =>
    lownerWithKeyedWindows key tail fun rest => next ((k, w) :: rest)

private theorem lownerWithKeyedWindows_eq {β : Type}
    (key : LownerFormulaIndex → LownerFormulaWindow → LownerArmReadKey)
    (windows : List (LownerFormulaIndex × LownerFormulaWindow))
    (next : List (LownerArmReadKey × LownerFormulaWindow) → β) :
    lownerWithKeyedWindows key windows next = next (windows.map (fun (i, w) => (key i w, w))) := by
  induction windows generalizing next with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨i, w⟩
    simp only [lownerWithKeyedWindows, lownerForceReadKey_eq, List.map_cons, ih]

private def lownerArmSortedLayout (indices : List LownerFormulaIndex) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) :=
  lownerWithKeyedWindows (fun i => lownerWindowKey i heads sources) (lownerIndexedWindows indices)
    (lownerWindowLayout Prod.fst lownerReadKeyLE)

private def lownerScoreJoinedWindows (debit : ℚ) :
    List LownerFormulaIndex → List LownerArmWindowCount → List GuardedAffineInterval
  | [], _ => []
  | i :: indices, counts =>
    let size := i.groups.windows.length
    lownerWinningTerms i.band (lownerArmCandidateForms debit (counts.take size)) ++
      lownerScoreJoinedWindows debit indices (counts.drop size)

private theorem lownerScoreJoinedWindows_eq (debit : ℚ) (indices : List LownerFormulaIndex)
    (count : LownerFormulaIndex → LownerFormulaWindow → LownerArmWindowCount) :
    lownerScoreJoinedWindows debit indices
        ((lownerIndexedWindows indices).map fun x => count x.1 x.2) =
      indices.flatMap (fun i => lownerWinningTerms i.band
        (lownerArmCandidateForms debit (i.groups.windows.map (count i)))) := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [lownerIndexedWindows, List.flatMap_cons, List.map_append, List.map_map,
      Function.comp_def] at ih ⊢
    rw [lownerScoreJoinedWindows]
    dsimp only
    rw [List.take_left' (List.length_map _), List.drop_left' (List.length_map _), ih]

/-- The complete key list for one mode, unit, and reached group. -/
def lownerArmGroupKeys (indices : List LownerFormulaIndex) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) : List LownerArmReadKey :=
  (lownerArmSortedLayout indices heads sources).map Prod.fst

/-- Strict observations for a shard of a fixed reached group. -/
def lownerArmKeyObservations (periods : ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (keys : List LownerArmReadKey) : List (LownerArmReadKey × (LownerArmSide × LownerArmSide)) :=
  lownerArmReadTable (lownerReadWindowKey periods sources) keys

theorem lownerArmKeyObservations_append (periods : ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (first rest : List LownerArmReadKey) :
    lownerArmKeyObservations periods sources (first ++ rest) =
      lownerArmKeyObservations periods sources first ++ lownerArmKeyObservations periods sources rest := by
  simp only [lownerArmKeyObservations, lownerArmReadTable_eq, List.map_append]

/-- Replay a group's complete windows using the exact observations of its key list. -/
def lownerArmGroupTermsFromTable (debit : ℚ) (indices : List LownerFormulaIndex) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (table : List (LownerArmReadKey × (LownerArmSide × LownerArmSide))) :
    List GuardedAffineInterval :=
  lownerScoreJoinedWindows debit indices
    (lownerJoinWindowTable (fun w => lownerApplyWindowRead (lownerArmPaired sources) w.2)
      (lownerArmSortedLayout indices heads sources) table)

/-- One strict read per sorted complete key. The restored list retains every window and its weight. -/
@[irreducible]
def lownerArmIndicesTermsSorted (debit : ℚ) (indices : List LownerFormulaIndex) (periods : ℕ)
    (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    List GuardedAffineInterval :=
  lownerWithWindowReads (fun w => lownerApplyWindowRead (lownerArmPaired sources) w.2) (lownerReadWindowKey periods sources)
    lownerForceRead (lownerArmSortedLayout indices heads sources) (lownerScoreJoinedWindows debit indices)

theorem lownerArmIndicesTermsSorted_eq_table (debit : ℚ) (indices : List LownerFormulaIndex)
    (periods : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    lownerArmIndicesTermsSorted debit indices periods heads sources =
      lownerArmGroupTermsFromTable debit indices heads sources
        (lownerArmKeyObservations periods sources (lownerArmGroupKeys indices heads sources)) := by
  rw [lownerArmIndicesTermsSorted,
    lownerWithWindowReads_eq_table _ _ _ (fun v k => lownerForceRead_eq v k)]
  simp only [lownerArmGroupTermsFromTable, lownerArmKeyObservations, lownerArmGroupKeys,
    lownerArmReadTable_eq, List.map_map, Function.comp_def]

theorem lownerArmIndicesTermsSorted_eq_reference (debit : ℚ) (indices : List LownerFormulaIndex)
    (periods : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    lownerArmIndicesTermsSorted debit indices periods heads sources =
      indices.flatMap (fun i => lownerArmIndexTerms debit i i.groups periods heads sources) := by
  rw [lownerArmIndicesTermsSorted, lownerWithWindowReads_eq_table _ _ _ (fun v k => lownerForceRead_eq v k)]
  simp only [lownerArmSortedLayout, lownerJoinWindowTable_eq, lownerWithKeyedWindows_eq,
    List.map_map, Function.comp_def, lownerArmIndexTerms]
  exact lownerScoreJoinedWindows_eq debit indices (fun i w =>
    lownerApplyWindowRead (lownerArmPaired sources) w (lownerReadWindowKey periods sources (lownerWindowKey i heads sources w)))

theorem lownerArmIndicesTermsSorted_eq_current (debit : ℚ) (indices : List LownerFormulaIndex)
    (periods : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    lownerArmIndicesTermsSorted debit indices periods heads sources =
      lownerArmIndicesTerms debit indices periods heads sources := by
  rw [lownerArmIndicesTermsSorted_eq_reference, lownerArmIndicesTerms_eq_reference]

#print axioms lownerArmIndicesTermsSorted_eq_reference
#print axioms lownerArmIndicesTermsSorted_eq_table
#print axioms lownerArmIndicesTermsSorted_eq_current

end CatalanCore.Uniform.Content.Generic.UR
