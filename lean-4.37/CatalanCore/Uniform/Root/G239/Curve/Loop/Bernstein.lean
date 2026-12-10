module

public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set Polynomial

theorem polynomial_lower_of_bernstein (p : ℝ[X]) (N : ℕ) (b : ℕ → ℝ) (m : ℝ)
    (hrep : p = ∑ i ∈ Finset.range (N+1), C (b i)*bernsteinPolynomial ℝ N i)
    (hb : ∀ i ∈ Finset.range (N+1), m ≤ b i) :
    ∀ x ∈ Icc (0:ℝ) 1, m ≤ p.eval x := by
  intro x hx
  have hnon (i : ℕ) : 0 ≤ (bernsteinPolynomial ℝ N i).eval x := by
    simp only [bernsteinPolynomial,eval_mul,eval_natCast,eval_pow,eval_X,eval_sub,eval_one]
    have hh : 0 ≤ 1-x := by linarith [hx.2]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _)) (pow_nonneg hh _)
  have hsum : (∑ i ∈ Finset.range (N+1), (bernsteinPolynomial ℝ N i).eval x) = 1 := by
    have h := congrArg (fun p : ℝ[X] => p.eval x) (bernsteinPolynomial.sum ℝ N)
    simpa only [eval_finsetSum,eval_one] using h
  calc
    m = ∑ i ∈ Finset.range (N+1), m*(bernsteinPolynomial ℝ N i).eval x := by
      rw [← Finset.mul_sum,hsum,mul_one]
    _ ≤ ∑ i ∈ Finset.range (N+1), b i*(bernsteinPolynomial ℝ N i).eval x := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hb i hi) (hnon i)
    _ = _ := by rw [hrep]; simp only [eval_finsetSum,eval_mul,eval_C]

#print axioms polynomial_lower_of_bernstein
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
