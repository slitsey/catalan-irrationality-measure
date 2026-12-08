module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaBlock

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- A single shifted head. Every order at the shift uses the same label. -/
structure LownerPoleHead where
  label : ℕ
  phase : ℚ
  move : ℚ

def LownerPoleHead.cutSource (head : LownerPoleHead) : LownerCutSource :=
  ⟨head.label, head.phase, -head.move⟩

/-- The first pole is strictly below the upper end of the frame. -/
def LownerPoleHead.reachTest (head : LownerPoleHead) (upper : ℚ) : RootAtom :=
  ⟨-head.phase, upper + head.move, true⟩

theorem LownerPoleHead.reachTest_holds (head : LownerPoleHead) (upper : ℚ) (x : ℝ) :
    (head.reachTest upper).holds x ↔ (head.phase : ℝ) * x - head.move < upper := by
  simp only [reachTest, RootAtom.holds, ite_true, Rat.cast_neg, Rat.cast_add]
  constructor <;> intro h <;> linarith

theorem LownerPoleHead.oppositeReachTest_holds (head : LownerPoleHead) (upper : ℚ) (x : ℝ) :
    (lownerOppositeGuard (head.reachTest upper)).holds x ↔
      (upper : ℝ) ≤ (head.phase : ℝ) * x - head.move := by
  simp only [lownerOppositeGuard, reachTest, RootAtom.holds, Bool.not_true, Bool.false_eq_true, ite_false,
    neg_neg, Rat.cast_neg, Rat.cast_add]
  constructor <;> intro h <;> linarith

/-- The reached flags returned by the index are in the source head order. -/
def lownerReachedLabels (heads : List LownerPoleHead) (flags : List Bool) : List ℕ :=
  (heads.zip flags).filterMap fun (head, reached) => if reached then some head.label else none

theorem mem_lownerReachedLabels_iff (heads : List LownerPoleHead) (flags : List Bool) (label : ℕ) :
    label ∈ lownerReachedLabels heads flags ↔
      ∃ head, (head, true) ∈ heads.zip flags ∧ head.label = label := by
  unfold lownerReachedLabels
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨⟨head, reached⟩, hmem, heq⟩
    cases reached
    · simp at heq
    · exact ⟨head, hmem, Option.some.inj heq⟩
  · rintro ⟨head, hmem, rfl⟩
    exact ⟨(head, true), hmem, rfl⟩

/-- Preserve geometry labels and the reached head phases for the counted view. -/
def lownerReachedCutView (groups : LownerCutGroups) (geometryLabels reached : List ℕ) :
    LownerCutGroups :=
  groups.view fun label => geometryLabels.contains label || reached.contains label

/-- The global maximum on the supplied terms. On a filtered frame it is the reached depth. -/
def lownerTermDepth (terms : List LownerHurwitzTerm) : ℕ :=
  terms.foldr (fun term depth => max term.order depth) 0

theorem lownerTermDepth_le_iff (terms : List LownerHurwitzTerm) (d : ℕ) :
    lownerTermDepth terms ≤ d ↔ ∀ term ∈ terms, term.order ≤ d := by
  induction terms with
  | nil => simp [lownerTermDepth]
  | cons term terms ih =>
    change max term.order (lownerTermDepth terms) ≤ d ↔
      ∀ t ∈ term :: terms, t.order ≤ d
    simp [max_le_iff, ih]

/-- The reached shifts determine the debit. Their highest terms determine the digits. -/
def lownerReachedDepth (terms : List LownerHurwitzTerm) (reached : List ℕ) : ℕ :=
  lownerTermDepth (terms.filter fun term => reached.contains term.label)

theorem lownerReachedDepth_le_iff (terms : List LownerHurwitzTerm) (reached : List ℕ) (d : ℕ) :
    lownerReachedDepth terms reached ≤ d ↔
      ∀ term ∈ terms, term.label ∈ reached → term.order ≤ d := by
  rw [lownerReachedDepth, lownerTermDepth_le_iff]
  simp only [List.mem_filter, List.contains_iff_mem]
  exact forall_congr' fun _ => and_imp

/-- Select the cached prefixes at reached heads of the supplied depth. -/
def lownerDepthPrefixes (prefixes : List (LownerHurwitzTerm × Array LownerDigit))
    (reached : List ℕ) (depth : ℕ) : List (LownerHurwitzTerm × Array LownerDigit) :=
  prefixes.filter fun entry => reached.contains entry.1.label && entry.1.order == depth

theorem mem_lownerDepthPrefixes_iff (prefixes : List (LownerHurwitzTerm × Array LownerDigit))
    (reached : List ℕ) (depth : ℕ) (entry : LownerHurwitzTerm × Array LownerDigit) :
    entry ∈ lownerDepthPrefixes prefixes reached depth ↔
      entry ∈ prefixes ∧ entry.1.label ∈ reached ∧ entry.1.order = depth := by
  simp [lownerDepthPrefixes]

#print axioms LownerPoleHead.reachTest_holds
#print axioms LownerPoleHead.oppositeReachTest_holds
#print axioms mem_lownerReachedLabels_iff
#print axioms lownerReachedDepth_le_iff
#print axioms mem_lownerDepthPrefixes_iff

end CatalanCore.Uniform.Content.Generic.UR
