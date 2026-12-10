module

public import CatalanCore.Uniform.Content.Generic.UR.LownerOrdinaryBlock

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The consecutive lower labels and parity-filtered upper labels in the guarded window. -/
theorem LownerLabelBounds.mem_labels (b : LownerLabelBounds) (par j : ℕ)
    (h : b.lower ≤ b.upper) :
    j ∈ b.labels par ↔ j < b.upper ∧ (j < b.lower ∨ j % 2 = par % 2) := by
  unfold LownerLabelBounds.labels LownerLabelBounds.tailCount
  simp only [List.mem_append, List.mem_range, List.mem_map]
  by_cases hp : b.lower % 2 = par % 2
  · simp only [ite_eq_left hp, add_zero]
    constructor
    · rintro (hj | ⟨i, hi, rfl⟩) <;> omega
    · rintro ⟨hu, hl | hpar⟩
      · exact Or.inl hl
      · by_cases hl : j < b.lower
        · exact Or.inl hl
        · exact Or.inr ⟨(j - b.lower) / 2, by omega, by omega⟩
  · simp only [ite_eq_right hp, add_zero]
    constructor
    · rintro (hj | ⟨i, hi, rfl⟩) <;> omega
    · rintro ⟨hu, hl | hpar⟩
      · exact Or.inl hl
      · by_cases hl : j < b.lower
        · exact Or.inl hl
        · exact Or.inr ⟨(j - (b.lower + 1)) / 2, by omega, by omega⟩

theorem LownerLabelBounds.mem_labels_either (b : LownerLabelBounds) (j : ℕ)
    (h : b.lower ≤ b.upper) :
    (j ∈ b.labels 0 ∨ j ∈ b.labels 1) ↔ j < b.upper := by
  rw [b.mem_labels 0 j h, b.mem_labels 1 j h]
  omega

theorem LownerLabelBounds.mem_labels_both (b : LownerLabelBounds) (j : ℕ)
    (h : b.lower ≤ b.upper) :
    (j ∈ b.labels 0 ∧ j ∈ b.labels 1) ↔ j < b.lower := by
  rw [b.mem_labels 0 j h, b.mem_labels 1 j h]
  omega

/-- Switching parity exchanges the sides without changing the block entries. -/
theorem lownerBlockEntry_swap (digits : ℕ → LownerDigit) (i j : ℕ) :
    lownerBlockEntry digits j i = lownerBlockEntry digits i j := by
  by_cases h : i = j
  · subst j
    rfl
  · have hh : j ≠ i := fun he => h he.symm
    simp only [lownerBlockEntry, ite_eq_right h, ite_eq_right hh]
    rw [show (digits i).value - (digits j).value = -((digits j).value - (digits i).value) by ring,
      show (i : ℚ) - (j : ℚ) = -((j : ℚ) - (i : ℚ)) by ring]
    rw [neg_div, div_neg, neg_neg]

/-- An unreachable pole is strictly after every present label, including every period. -/
theorem lownerOrdinary_unreached_after_label {upper phase x y : ℝ} {j : ℕ}
    (hx : 0 ≤ x) (hUnreached : upper ≤ phase * x)
    (hLabel : y + (j : ℝ) * x < upper) (k : ℕ) :
    y + (j : ℝ) * x < (phase + (k : ℝ)) * x := by
  exact (hLabel.trans_le hUnreached).trans_le
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg k)) hx)

/-- The active ordinary Hurwitz digit includes all periods before its node, and
    includes the node's own period exactly if its phase is below the residue. -/
theorem lownerOrdinary_period_before_node {phase w : ℝ}
    (hPhase : 0 < phase ∧ phase ≤ 1) (hW : 0 < w ∧ w < 1) (k j : ℕ) :
    phase + (k : ℝ) < w + (j : ℝ) ↔ k < j ∨ k = j ∧ phase < w := by
  rcases lt_trichotomy k j with h | h | h
  · have hc : (k : ℝ) + 1 ≤ j := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    simp only [h, true_or, iff_true]
    linarith [hPhase.2, hW.1]
  · subst j
    simp
  · have hc : (j : ℝ) + 1 ≤ k := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    simp only [not_lt_of_ge h.le, h.ne', false_and, or_false, iff_false]
    linarith [hPhase.1, hW.2]

/-- B25 zero rows use exactly the entries of the ordinary block being read. -/
theorem lownerOrdinary_zeroRows_mem
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (key : LownerOrdinaryWindowKey)
    (i : ℕ) :
    let B := lownerOrdinaryReadBlock sources key
    i ∈ B.zeroRows ↔ i ∈ B.rows ∧ ∀ j ∈ B.columns, B.entry i j = 0 := by
  simp [lownerOrdinaryReadBlock, LownerOrdinaryBlock.entry, List.all_eq_true]
  intro _
  rfl

theorem lownerOrdinary_zeroColumns_mem
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (key : LownerOrdinaryWindowKey)
    (j : ℕ) :
    let B := lownerOrdinaryReadBlock sources key
    j ∈ B.zeroColumns ↔ j ∈ B.columns ∧ ∀ i ∈ B.rows, B.entry i j = 0 := by
  simp [lownerOrdinaryReadBlock, LownerOrdinaryBlock.entry, List.all_eq_true]
  intro _
  rfl

/-- L2 trims only zero rows at the early label, with every opposite label equal to it. -/
theorem lownerOrdinary_earlyRows_mem
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (key : LownerOrdinaryWindowKey)
    (i : ℕ) :
    let B := lownerOrdinaryReadBlock sources key
    i ∈ B.earlyRows ↔ i ∈ B.zeroRows ∧ i = 0 ∧ key.beforeFirst = true ∧
      ∀ j ∈ B.columns, j = i := by
  simp [lownerOrdinaryReadBlock, List.all_eq_true, and_assoc]
  tauto

theorem lownerOrdinary_earlyColumns_mem
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (key : LownerOrdinaryWindowKey)
    (j : ℕ) :
    let B := lownerOrdinaryReadBlock sources key
    j ∈ B.earlyColumns ↔ j ∈ B.zeroColumns ∧ j = 0 ∧ key.beforeFirst = true ∧
      ∀ i ∈ B.rows, i = j := by
  simp [lownerOrdinaryReadBlock, List.all_eq_true, and_assoc]
  tauto

#print axioms LownerLabelBounds.mem_labels
#print axioms lownerBlockEntry_swap
#print axioms lownerOrdinary_period_before_node
#print axioms lownerOrdinary_unreached_after_label
#print axioms lownerOrdinary_zeroRows_mem
#print axioms lownerOrdinary_zeroColumns_mem
#print axioms lownerOrdinary_earlyRows_mem
#print axioms lownerOrdinary_earlyColumns_mem

end CatalanCore.Uniform.Content.Generic.UR
