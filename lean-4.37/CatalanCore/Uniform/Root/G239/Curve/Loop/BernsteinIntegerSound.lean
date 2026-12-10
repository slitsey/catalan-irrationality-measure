module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightArithmetic
public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open scoped BigOperators

theorem bernsteinInteger_sum (as : List ℤ) (cs ws : List ℕ) :
    bernsteinInteger as cs ws=∑ j ∈ Finset.range as.length,
      as.getD j 0*(cs.getD j 0:ℤ)*(ws.getD j 0:ℤ)*2^j := by
  induction as generalizing cs ws with
  | nil => simp [bernsteinInteger]
  | cons a as ih =>
    cases cs with
    | nil => simp [bernsteinInteger]
    | cons c cs =>
      cases ws with
      | nil => simp [bernsteinInteger]
      | cons w ws =>
        simp only [bernsteinInteger,List.length_cons,Finset.sum_range_succ',
          List.getD_cons_zero,List.getD_cons_succ,pow_zero,mul_one,ih]
        rw [Finset.mul_sum]
        conv_rhs => rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        simp only [pow_succ]
        ring

#print axioms bernsteinInteger_sum
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
