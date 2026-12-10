module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ChebyshevBasis

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Polynomial

theorem chebyshev_U_difference {a b τ : ℂ} (hab : a * b = 1) (hs : a + b = 2 * τ) (m : ℕ) :
    a ^ m - b ^ m = (a - b) * (Polynomial.Chebyshev.U ℂ ((m : ℤ) - 1)).eval τ := by
  induction m using Nat.twoStepInduction with
  | zero => simp [Polynomial.Chebyshev.U_neg_one]
  | one => simp [Polynomial.Chebyshev.U_zero]
  | more m hm hm1 =>
    have hm1' : a ^ (m + 1) - b ^ (m + 1) =
        (a - b) * (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval τ := by
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hm1
    rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m : ℤ) - 1) + 2 by omega,
      Polynomial.Chebyshev.U_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      sub_add_cancel]
    calc
      _ = (a + b) * (a ^ (m + 1) - b ^ (m + 1)) - (a * b) * (a ^ m - b ^ m) := by
        simp only [pow_succ]
        ring
      _ = _ := by rw [hs, hab, hm1', hm]; ring

theorem z₂_pow_sub_z₁_pow (z : ℂ) (m : ℕ) :
    z₂ z ^ m - z₁ z ^ m =
      2 * sq z * (Polynomial.Chebyshev.U ℂ ((m : ℤ) - 1)).eval z := by
  have hh := chebyshev_U_difference
    (show z₂ z * z₁ z = 1 by rw [mul_comm]; exact z₁_mul_z₂ z)
    (show z₂ z + z₁ z = 2 * z by rw [add_comm]; exact z₁_add_z₂ z) m
  rw [show z₂ z - z₁ z = 2 * sq z by unfold z₂ z₁; ring] at hh
  exact hh

noncomputable def branchPolynomial {n : ℕ} (x : Fin n → ℂ) : Polynomial ℂ :=
  ∑ r : Fin n, Polynomial.monomial (r : ℕ) (x r)

noncomputable def differencePolynomial {n : ℕ} (x : Fin n → ℂ) : Polynomial ℂ :=
  ∑ r : Fin n, Polynomial.C (2 * x r) * Polynomial.Chebyshev.U ℂ ((r : ℤ) - 1)

theorem eval_branchPolynomial {n : ℕ} (x : Fin n → ℂ) (z : ℂ) :
    (branchPolynomial x).eval z = ∑ r : Fin n, x r * z ^ (r : ℕ) := by
  simp only [branchPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem branchPolynomial_difference {n : ℕ} (x : Fin n → ℂ) (z : ℂ) :
    (branchPolynomial x).eval (z₂ z) - (branchPolynomial x).eval (z₁ z) =
      sq z * (differencePolynomial x).eval z := by
  rw [eval_branchPolynomial, eval_branchPolynomial, ← Finset.sum_sub_distrib]
  simp only [differencePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_sub, z₂_pow_sub_z₁_pow]
  ring

theorem exists_branch_sum_of_polynomial {P : Polynomial ℂ} {n : ℕ} (hP : P.natDegree < n) :
    ∃ x : Fin n → ℂ, ∀ z : ℂ,
      P.eval z = (branchPolynomial x).eval (z₂ z) + (branchPolynomial x).eval (z₁ z) := by
  obtain ⟨a, ha⟩ := exists_chebyshev_expansion hP
  refine ⟨fun r => a r / 2, ?_⟩
  intro z
  rw [ha, Polynomial.eval_finsetSum, eval_branchPolynomial, eval_branchPolynomial, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [Polynomial.eval_mul, Polynomial.eval_C, chebyshev_eval_branches]
  simp only [zpow_natCast]
  ring

#print axioms branchPolynomial_difference
#print axioms exists_branch_sum_of_polynomial

end CatalanCore.Uniform.Decay.Machine.RH.Beta
