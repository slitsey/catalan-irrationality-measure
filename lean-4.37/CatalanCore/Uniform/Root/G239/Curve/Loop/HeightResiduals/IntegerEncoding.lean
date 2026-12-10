module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.DerivativeDivision
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Representation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ComplexChebyshevEval

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.Direct.Packed
open CatalanCore.Uniform.Decay.Machine.Fast.Packing

 theorem packIntegers_eq_packInt (width : ℕ) (cs : List ℤ) :
    packIntegers width cs=packInt (2^width:ℕ) cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp only [packIntegers,packInt,ih]

 theorem integerMass_eq_sum (cs : List ℤ) : integerMass cs=(cs.map Int.natAbs).sum := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp only [integerMass,List.map_cons,List.sum_cons,ih]

 theorem scalarPolynomial_coeff (cs : List ℤ) (j : ℕ) :
    (Packed.scalarPolynomial cs).coeff j=(cs.getD j 0:GaussianInt) := by
  induction cs generalizing j with
  | nil => simp [Packed.scalarPolynomial]
  | cons a cs ih =>
    cases j with
    | zero => simp [Packed.scalarPolynomial]
    | succ j =>
      simp only [Packed.scalarPolynomial,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X_mul,
        List.getD_cons_succ,ih,Nat.succ_ne_zero,if_false,zero_add]

 theorem scalarPolynomial_horner (cs : List ℤ) :
    Packed.scalarPolynomial cs=(hornerPolynomial cs).map (Int.castRingHom GaussianInt) := by
  induction cs with
  | nil => simp [Packed.scalarPolynomial,hornerPolynomial]
  | cons a cs ih => simp [Packed.scalarPolynomial,hornerPolynomial,ih]

 theorem scalarPolynomial_complex_eval (cs : List ℤ) (z : ℂ) :
    (Packed.scalarPolynomial cs).eval₂ GaussianInt.toComplex z=
      ((hornerPolynomial cs).map (Int.castRingHom ℂ)).eval z := by
  rw [scalarPolynomial_horner,Polynomial.eval₂_map,Polynomial.eval_map]
  have he : GaussianInt.toComplex.comp (Int.castRingHom GaussianInt)=Int.castRingHom ℂ := by ext a; simp
  rw [he]

 theorem scalar_encodes (width pole : ℕ) (cs : List ℤ) (den : Powers)
    (hlen : cs.length≤2*pole+1) :
    Encodes width ⟨(packIntegers width cs,0),den,pole,integerMass cs⟩ (Packed.scalarPolynomial cs) := by
  refine ⟨?_,?_,?_⟩
  · simp only [encode,scalarPolynomial_eval,packIntegers_eq_packInt]
    simp
  · change (Packed.scalarPolynomial cs).natDegree≤2*pole
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [scalarPolynomial_coeff,List.getD_eq_default cs 0 (by omega)]
    simp
  · simpa only [integerMass_eq_sum] using Packed.scalarPolynomial_mass cs

#print axioms scalar_encodes
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals


