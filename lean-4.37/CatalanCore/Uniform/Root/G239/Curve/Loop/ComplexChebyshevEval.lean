module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ChebyshevEval
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PowerBernstein
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open scoped BigOperators

theorem hornerPolynomial_map_int_complex (cs : List ℤ) :
    hornerPolynomial (cs.map (Int.castRingHom ℂ)) =
      (hornerPolynomial cs).map (Int.castRingHom ℂ) := by
  induction cs with
  | nil => simp [hornerPolynomial]
  | cons a cs ih =>
    simp only [List.map_cons,hornerPolynomial,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,ih]

theorem chebyshevCombination_eval_complex (cs : List ℤ) (j : ℤ) (s : ℂ) :
    ((chebyshevCombination cs j).map (Int.castRingHom ℂ)).eval (2*s)=
      ∑ i ∈ Finset.range cs.length,
        (cs.getD i 0:ℂ)*(Chebyshev.T ℂ (j+(i:ℤ))).eval (2*s-1) := by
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

theorem hornerPolynomial_map_hom {R S : Type*} [CommRing R] [CommRing S]
    (cs : List R) (f : R →+* S) :
    hornerPolynomial (cs.map f)=(hornerPolynomial cs).map f := by
  induction cs with
  | nil => simp [hornerPolynomial]
  | cons a cs ih =>
    simp only [List.map_cons,hornerPolynomial,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X,ih]

theorem realPowerPolynomial_complex_chebyshev (cs : List ℤ) (z : ℂ) :
    ((realPowerPolynomial (chebyshevPower cs)).map Complex.ofRealHom).eval z=
      ∑ i ∈ Finset.range cs.length,
        (cs.getD i 0:ℂ)*(Chebyshev.T ℂ (i:ℤ)).eval (2*z-1) := by
  rw [realPowerPolynomial,hornerPolynomial_map_int,chebyshevPower_spec,
    Polynomial.map_comp,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    Polynomial.map_map]
  have he : Complex.ofRealHom.comp (Int.castRingHom ℝ)=Int.castRingHom ℂ := by
    ext x
    simp
  rw [he]
  simpa only [eval_comp,eval_mul,eval_C,eval_X,map_ofNat,eval_ofNat,zero_add] using
    chebyshevCombination_eval_complex cs 0 z

#print axioms realPowerPolynomial_complex_chebyshev
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
