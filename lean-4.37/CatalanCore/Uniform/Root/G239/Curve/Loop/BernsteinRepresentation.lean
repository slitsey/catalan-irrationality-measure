module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.BernsteinIdentity

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Polynomial
open scoped BigOperators

theorem bernstein_monomial_representation (N j : ℕ) (hj : j≤N) (a : ℝ) :
    C a*X^j=∑ i ∈ Finset.range (N+1),
      C (a*(Nat.choose i j:ℝ)/(Nat.choose N j:ℝ))*bernsteinPolynomial ℝ N i := by
  have hc : (Nat.choose N j:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hj))
  calc
    _ = C (a/(Nat.choose N j:ℝ))*(C (Nat.choose N j:ℝ)*X^j) := by
      rw [← mul_assoc,← map_mul,div_mul_cancel₀ _ hc]
    _ = C (a/(Nat.choose N j:ℝ))*(∑ i ∈ Finset.range (N+1),
        C (Nat.choose i j:ℝ)*bernsteinPolynomial ℝ N i) := by
      rw [bernstein_monomial_weighted N j hj]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← mul_assoc,← map_mul]
      congr 2
      ring

theorem bernstein_power_representation (N : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ Finset.range (N+1), C (a j)*X^j)=
      ∑ i ∈ Finset.range (N+1),
        C (∑ j ∈ Finset.range (N+1), a j*(Nat.choose i j:ℝ)/(Nat.choose N j:ℝ))*
          bernsteinPolynomial ℝ N i := by
  calc
    _ = ∑ j ∈ Finset.range (N+1), ∑ i ∈ Finset.range (N+1),
        C (a j*(Nat.choose i j:ℝ)/(Nat.choose N j:ℝ))*bernsteinPolynomial ℝ N i := by
      apply Finset.sum_congr rfl
      intro j hj
      exact bernstein_monomial_representation N j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (a j)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_sum,Finset.sum_mul]

#print axioms bernstein_power_representation
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
