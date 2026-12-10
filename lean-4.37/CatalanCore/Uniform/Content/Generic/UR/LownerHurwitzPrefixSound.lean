module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaBlock

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

private theorem lownerHurwitz_prefix_succ (t : LownerHurwitzTerm) (n : ℕ) :
    t.prefix (n + 1) = (t.prefix n).push (((t.prefix n).back?.getD LownerDigit.zero).add (t.digit n)) := by
  rw [LownerHurwitzTerm.prefix, LownerHurwitzTerm.prefix, List.range_succ, List.foldl_append]
  rfl

/-- The stored prefix has an empty initial value and one entry per
completed period. The two components are the exact rational sums. -/
theorem lownerHurwitz_prefix_read (t : LownerHurwitzTerm) (n : ℕ) :
    (t.prefix n).size = n + 1 ∧
      ∀ j ≤ n, (t.prefix n)[j]? = some
        ⟨∑ k ∈ range j, (t.digit k).value, ∑ k ∈ range j, (t.digit k).derivative⟩ := by
  induction n with
  | zero =>
    refine ⟨by simp [LownerHurwitzTerm.prefix], ?_⟩
    intro j hj
    have hj' : j = 0 := by omega
    subst j
    simp [LownerHurwitzTerm.prefix, LownerDigit.zero]
  | succ n ih =>
    rw [lownerHurwitz_prefix_succ]
    refine ⟨by rw [Array.size_push, ih.1], ?_⟩
    intro j hj
    rw [Array.getElem?_push, ih.1]
    by_cases he : j = n + 1
    · subst j
      rw [if_pos rfl, Array.back?_eq_getElem?, ih.1, Nat.add_sub_cancel, ih.2 n le_rfl]
      simp only [Option.getD_some, LownerDigit.add, Finset.sum_range_succ]
    · rw [if_neg he]
      exact ih.2 j (by omega)

/-- The value component agrees with the simple translated pole summand. -/
theorem lownerHurwitz_simple_value (label : ℕ) (phase coeff : ℚ) (k : ℕ) :
    ((⟨label, phase, 1, coeff⟩ : LownerHurwitzTerm).digit k).value =
      coeff * (phase + k)⁻¹ := by
  simp [LownerHurwitzTerm.digit, div_eq_mul_inv]

/-- The derivative component agrees with the normalized derivative pole
summand, including the total rational inverse convention. -/
theorem lownerHurwitz_simple_derivative (label : ℕ) (phase coeff : ℚ) (k : ℕ) :
    ((⟨label, phase, 1, coeff⟩ : LownerHurwitzTerm).digit k).derivative =
      (-coeff) * (phase + k)⁻¹ ^ 2 := by
  simp [LownerHurwitzTerm.digit, div_eq_mul_inv, pow_two, mul_assoc]

#print axioms lownerHurwitz_prefix_read
#print axioms lownerHurwitz_simple_value
#print axioms lownerHurwitz_simple_derivative

end CatalanCore.Uniform.Content.Generic.UR
