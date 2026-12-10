module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Polynomial

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem betaFieldMoment_lower (i : ℕ) (hi : i < p - 1) :
    (∑ x : ZMod p, x ^ i) = 0 := by
  apply FiniteField.sum_pow_lt_card_sub_one
  simpa only [ZMod.card] using hi

theorem betaFieldMoment_top : (∑ x : ZMod p, x ^ (p - 1)) = -1 := by
  classical
  have h0 : p - 1 ≠ 0 := by have := hp.out.one_lt; omega
  have hsum : (∑ x ∈ (univ : Finset (ZMod p)).erase 0, x ^ (p - 1)) =
      ((p - 1 : ℕ) : ZMod p) := by
    calc
      _ = ∑ _x ∈ (univ : Finset (ZMod p)).erase 0, (1 : ZMod p) := by
        apply sum_congr rfl
        intro x hx
        exact ZMod.pow_card_sub_one_eq_one (mem_erase.mp hx).1
      _ = _ := by
        simp [card_erase_of_mem (mem_univ (0 : ZMod p)), ZMod.card]
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : ZMod p)), hsum, zero_pow h0, add_zero]
  rw [Nat.cast_sub hp.out.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem betaFieldMoment_eval (P : (ZMod p)[X]) (j : ℕ) :
    (∑ x : ZMod p, P.eval x * x ^ j) =
      ∑ i ∈ range (P.natDegree + 1), P.coeff i * ∑ x : ZMod p, x ^ (i+j) := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc, ← pow_add]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- The jet orthogonality step of BC-1. A function satisfying the first
`m` moment conditions is exactly a polynomial function below `p - m`. -/
theorem betaJet_degree_iff (f : ZMod p → ZMod p) {m : ℕ} (hm : m ≤ p) :
    (∀ j < m, ∑ x : ZMod p, f x * x ^ j = 0) ↔
    ∃ P : (ZMod p)[X], P.degree < (p - m : ℕ) ∧ ∀ x : ZMod p, P.eval x = f x := by
  classical
  constructor
  · intro h
    let P := Lagrange.interpolate (univ : Finset (ZMod p)) id f
    have hpdeg : P.degree < p := by
      simpa only [P, card_univ, ZMod.card] using
        (Lagrange.degree_interpolate_lt (v := id) (s := (univ : Finset (ZMod p)))
          (r := f) Function.injective_id.injOn)
    have hEval (x : ZMod p) : P.eval x = f x :=
      Lagrange.eval_interpolate_at_node f Function.injective_id.injOn (mem_univ x)
    refine ⟨P, ?_, hEval⟩
    by_cases hp0 : P = 0
    · simp [hp0]
    have hn : P.natDegree < p := (natDegree_lt_iff_degree_lt hp0).mpr hpdeg
    apply (natDegree_lt_iff_degree_lt hp0).mp
    by_contra! hlarge
    let j := p - 1 - P.natDegree
    have hj : j < m := by dsimp [j]; omega
    have ht : P.natDegree + j = p - 1 := by dsimp [j]; omega
    have hz := h j hj
    simp_rw [← hEval] at hz
    rw [betaFieldMoment_eval, Finset.sum_range_succ, ht, betaFieldMoment_top] at hz
    have hlow : (∑ i ∈ range P.natDegree, P.coeff i * ∑ x : ZMod p, x ^ (i+j)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [betaFieldMoment_lower _ (by have := mem_range.mp hi; omega), mul_zero]
    rw [hlow, zero_add, mul_neg_one, neg_eq_zero] at hz
    exact leadingCoeff_ne_zero.mpr hp0 hz
  · rintro ⟨P, hP, hEval⟩ j hj
    simp_rw [← hEval]
    rw [betaFieldMoment_eval]
    apply sum_eq_zero
    intro i hi
    by_cases h0 : P = 0
    · simp [h0]
    have hn := (natDegree_lt_iff_degree_lt h0).mpr hP
    have hi' := mem_range.mp hi
    rw [betaFieldMoment_lower _ (by omega), mul_zero]

end

end CatalanCore.Uniform.Content.Generic.UR
