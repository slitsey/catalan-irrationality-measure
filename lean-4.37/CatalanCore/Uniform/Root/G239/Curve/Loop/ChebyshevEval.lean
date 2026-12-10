module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ChebyshevPowerSound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PowerBernstein
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open scoped BigOperators

theorem hornerPolynomial_map_int (cs : List ℤ) :
    hornerPolynomial (cs.map (Int.castRingHom ℝ)) =
      (hornerPolynomial cs).map (Int.castRingHom ℝ) := by
  induction cs with
  | nil => simp [hornerPolynomial]
  | cons a cs ih =>
    simp only [List.map_cons,hornerPolynomial,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,ih]

theorem chebyshevCombination_eval (cs : List ℤ) (j : ℤ) (s : ℝ) :
    ((chebyshevCombination cs j).map (Int.castRingHom ℝ)).eval (2*s)=
      ∑ i ∈ Finset.range cs.length,
        (cs.getD i 0:ℝ)*(Chebyshev.T ℝ (j+(i:ℤ))).eval (2*s-1) := by
  induction cs generalizing j with
  | nil => simp [chebyshevCombination]
  | cons a cs ih =>
    rw [chebyshevCombination,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_comp,
      Chebyshev.map_T]
    simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,eval_add,eval_mul,
      eval_C,eval_comp,eval_sub,eval_X,eval_one,ih,List.length_cons,
      Finset.sum_range_succ',List.getD_cons_zero,List.getD_cons_succ,Nat.cast_zero,
      add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 3 <;> push_cast <;> ring

theorem realPowerPolynomial_chebyshev (cs : List ℤ) (s : ℝ) :
    (realPowerPolynomial (chebyshevPower cs)).eval s=
      ∑ i ∈ Finset.range cs.length,
        (cs.getD i 0:ℝ)*(Chebyshev.T ℝ (i:ℤ)).eval (2*s-1) := by
  rw [realPowerPolynomial,hornerPolynomial_map_int,chebyshevPower_spec,
    eval_comp,eval_mul,eval_C,eval_X,chebyshevCombination_eval]
  simp only [zero_add]

#print axioms realPowerPolynomial_chebyshev
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
