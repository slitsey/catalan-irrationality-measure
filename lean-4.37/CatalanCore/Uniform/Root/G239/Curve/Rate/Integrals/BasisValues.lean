module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.ChebyshevPrimitive

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial Polynomial.Chebyshev

def quarterCos (n : ℕ) : ℤ := if n%4=0 then 1 else if n%4=2 then -1 else 0
def quarterSin (n : ℕ) : ℤ := if n%4=1 then 1 else if n%4=3 then -1 else 0

theorem quarterCos_add_two (n : ℕ) : quarterCos (n+2) = -quarterCos n := by
  unfold quarterCos
  split_ifs <;> omega

theorem quarterCos_pred (n : ℕ) (hn : 0<n) : quarterCos (n-1)=quarterSin n := by
  unfold quarterCos quarterSin
  split_ifs <;> omega

theorem chebyshev_T_zero (n : ℕ) : (T ℝ (n:ℤ)).eval 0=(quarterCos n:ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [quarterCos]
  | one => norm_num [quarterCos]
  | more n ih0 ih1 =>
    rw [show ((n+2:ℕ):ℤ)=(n:ℤ)+2 by omega,T_add_two]
    simp only [eval_sub,eval_mul,eval_ofNat,eval_X,mul_zero,zero_mul,zero_sub]
    rw [ih0,quarterCos_add_two]
    simp

theorem chebyshev_U_zero (n : ℕ) : (U ℝ (n:ℤ)).eval 0=(quarterCos n:ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [quarterCos]
  | one => norm_num [quarterCos]
  | more n ih0 ih1 =>
    rw [show ((n+2:ℕ):ℤ)=(n:ℤ)+2 by omega,U_add_two]
    simp only [eval_sub,eval_mul,eval_ofNat,eval_X,mul_zero,zero_mul,zero_sub]
    rw [ih0,quarterCos_add_two]
    simp

theorem chebyshev_T_derivative_zero (n : ℕ) :
    (derivative (T ℝ (n:ℤ))).eval 0=(n:ℝ)*(quarterSin n:ℝ) := by
  rcases n with _ | n
  · norm_num [quarterSin]
  have hpos : 0<n+1 := by omega
  rw [T_derivative_eq_U,eval_mul,eval_intCast,
    ← show ((n+1-1:ℕ):ℤ)=((n+1:ℕ):ℤ)-1 by omega,chebyshev_U_zero,
    quarterCos_pred (n+1) hpos]
  norm_cast

#print axioms chebyshev_T_zero
#print axioms chebyshev_T_derivative_zero
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
