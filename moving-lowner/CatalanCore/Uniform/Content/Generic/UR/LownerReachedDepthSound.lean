module

public import CatalanCore.Uniform.Content.Generic.UR.LownerReachedDepth

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The physical reach test for one translated head at the prime coordinate. -/
def LownerPoleHead.reaches (head : LownerPoleHead) (upper : ℚ) (x : ℝ) : Prop :=
  (head.phase : ℝ) * x - head.move < upper

/-- Each stored flag is exactly the truth value of its own signed guard. -/
theorem LownerPoleHead.signedReachTest_holds (head : LownerPoleHead) (upper : ℚ)
    (x : ℝ) (flag : Bool) :
    (if flag then head.reachTest upper else lownerOppositeGuard (head.reachTest upper)).holds x ↔
      (flag = true ↔ head.reaches upper x) := by
  cases flag <;> simp [LownerPoleHead.reaches, LownerPoleHead.reachTest_holds,
    LownerPoleHead.oppositeReachTest_holds, not_lt]

/-- The reference list in source order, using the physical reach predicate. -/
noncomputable def lownerPhysicalReachLabels (heads : List LownerPoleHead) (upper : ℚ)
    (x : ℝ) : List ℕ := by
  classical
  exact (heads.filter fun head => decide (head.reaches upper x)).map LownerPoleHead.label

theorem mem_lownerPhysicalReachLabels_iff
    (heads : List LownerPoleHead) (upper : ℚ) (x : ℝ) (label : ℕ) :
    label ∈ lownerPhysicalReachLabels heads upper x ↔
      ∃ head ∈ heads, head.reaches upper x ∧ head.label = label := by
  classical
  simp [lownerPhysicalReachLabels, List.mem_map, List.mem_filter, and_assoc]

/-- A live head mask reads the physical head list once its alignment and its signed
guards are known. This applies equally to the translated and the zero-move read. -/
theorem lownerReachedLabels_eq_physical
    (heads : List LownerPoleHead) (flags : List Bool) (upper : ℚ) (x : ℝ)
    (hLength : flags.length = heads.length)
    (hGuards : ∀ head flag, (head, flag) ∈ heads.zip flags →
      (if flag then head.reachTest upper else
        lownerOppositeGuard (head.reachTest upper)).holds x) :
    lownerReachedLabels heads flags = lownerPhysicalReachLabels heads upper x := by
  classical
  induction heads generalizing flags with
  | nil => simp [lownerReachedLabels, lownerPhysicalReachLabels]
  | cons head heads ih =>
    cases flags with
    | nil => simp at hLength
    | cons flag flags =>
      have hHere := (head.signedReachTest_holds upper x flag).mp
        (hGuards head flag (by simp))
      have hTail := ih flags (by simpa using hLength) (by
        intro h b hb
        exact hGuards h b (by simp [hb]))
      cases flag
      · have hOutside : ¬ head.reaches upper x := by simpa using hHere
        simpa [lownerReachedLabels, lownerPhysicalReachLabels, hOutside] using hTail
      · have hInside : head.reaches upper x := by simpa using hHere
        simpa [lownerReachedLabels, lownerPhysicalReachLabels, hInside] using
          congrArg (List.cons head.label) hTail

/-- Under the mask guards, the debit is controlled exactly by the highest physically reached
order. The same label can carry more than one order. -/
theorem lownerReachedDepth_le_iff_physical
    (terms : List LownerHurwitzTerm) (heads : List LownerPoleHead) (flags : List Bool)
    (upper : ℚ) (x : ℝ) (d : ℕ)
    (hLength : flags.length = heads.length)
    (hGuards : ∀ head flag, (head, flag) ∈ heads.zip flags →
      (if flag then head.reachTest upper else
        lownerOppositeGuard (head.reachTest upper)).holds x) :
    lownerReachedDepth terms (lownerReachedLabels heads flags) ≤ d ↔
      ∀ term ∈ terms,
        (∃ head ∈ heads, head.reaches upper x ∧ head.label = term.label) → term.order ≤ d := by
  rw [lownerReachedLabels_eq_physical heads flags upper x hLength hGuards,
    lownerReachedDepth_le_iff]
  simp only [mem_lownerPhysicalReachLabels_iff]

#print axioms LownerPoleHead.signedReachTest_holds
#print axioms lownerReachedLabels_eq_physical
#print axioms lownerReachedDepth_le_iff_physical

end CatalanCore.Uniform.Content.Generic.UR
