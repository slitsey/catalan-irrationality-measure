module
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Polynomial intervalIntegral
 noncomputable def chebyshevPrimitive (n : ℕ) : Polynomial ℝ :=
  (1-X^2)*(Chebyshev.T ℝ (n:ℤ)).derivative+X*Chebyshev.T ℝ (n:ℤ)
 theorem chebyshevPrimitive_derivative (n : ℕ) :
    (chebyshevPrimitive n).derivative=C (1-(n:ℝ)^2)*Chebyshev.T ℝ (n:ℤ) := by
  have h := Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R:=ℝ) (n:ℤ)
  simp only [Function.iterate_succ,Function.iterate_one,Function.iterate_zero,Function.comp_apply,Function.id_def] at h
  simp only [chebyshevPrimitive,derivative_add,derivative_mul,derivative_sub,
    derivative_one,derivative_pow,derivative_X]
  simp only [map_sub,map_pow,map_one,map_natCast,map_ofNat]
  linear_combination (norm := (push_cast; ring_nf)) h
 theorem integral_chebyshev_mul (n : ℕ) :
    (1-(n:ℝ)^2)*(∫x in (-1:ℝ)..1,(Chebyshev.T ℝ (n:ℤ)).eval x)=
      1+(-1:ℝ)^n := by
  have hFTC := integral_eq_sub_of_hasDerivAt
    (fun x _ => (chebyshevPrimitive n).hasDerivAt x)
    ((chebyshevPrimitive n).derivative.continuous.intervalIntegrable (-1) 1)
  simp only [chebyshevPrimitive_derivative,eval_mul,eval_C,integral_const_mul] at hFTC
  rw [hFTC]
  simp [chebyshevPrimitive,Chebyshev.T_eval_one,Chebyshev.T_eval_neg_one]
 theorem integral_chebyshev (n : ℕ) :
    (∫x in (-1:ℝ)..1,(Chebyshev.T ℝ (n:ℤ)).eval x)=
      (1+(-1:ℝ)^n)/(1-(n:ℝ)^2) := by
  by_cases hn : n=1
  · subst n
    norm_num [Chebyshev.T_one,integral_id]
  · have hd : 1-(n:ℝ)^2≠0 := by
      have hnat : (n:ℝ)≠1 := by exact_mod_cast hn
      have hn0 : 0≤(n:ℝ) := Nat.cast_nonneg n
      intro hz
      apply hnat
      exact (sq_eq_sq₀ hn0 zero_le_one).mp (by linarith)
    exact (eq_div_iff hd).mpr (by simpa only [mul_comm] using integral_chebyshev_mul n)
#print axioms chebyshevPrimitive_derivative
#print axioms integral_chebyshev_mul
#print axioms integral_chebyshev
end CatalanCore.Uniform.Decay.Machine.Direct
