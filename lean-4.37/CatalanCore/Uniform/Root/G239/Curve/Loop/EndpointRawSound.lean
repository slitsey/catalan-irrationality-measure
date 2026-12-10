module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.EndpointRaw
public import CatalanCore.Uniform.Root.G239.Curve.Loop.DecodedChebyshev
public import CatalanCore.Uniform.Root.G239.Curve.Loop.InputMeaning
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelPoint
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct Polynomial

theorem scalarPolynomial_eval_one (cs : List ℤ) :
    (Packed.scalarPolynomial cs).eval₂ GaussianInt.toComplex 1=(cs.sum:ℂ) := by
  induction cs with
  | nil => simp [Packed.scalarPolynomial]
  | cons a cs ih => simp [Packed.scalarPolynomial,ih]

theorem scalarPolynomial_eval_neg_one (cs : List ℤ) :
    (Packed.scalarPolynomial cs).eval₂ GaussianInt.toComplex (-1)=(alternatingSum cs:ℂ) := by
  induction cs with
  | nil => simp [Packed.scalarPolynomial,alternatingSum]
  | cons a cs ih =>
    have hc : (a:Polynomial GaussianInt).eval₂ GaussianInt.toComplex (-1)=(a:ℂ) := by
      exact map_intCast (Polynomial.eval₂RingHom GaussianInt.toComplex (-1)) a
    simp only [Packed.scalarPolynomial,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,ih,
      alternatingSum,Int.cast_sub,map_intCast]
    rw [hc]
    ring

namespace G239

theorem inputFunction_endpoint (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0) (start : Bool) :
    inputFunction p (if start then 0 else 1)=
      KernelPoint.complexPair (endpointRaw p start)/(2*(unitScale:ℂ)) := by
  have hI : GaussianInt.toComplex (⟨0,1⟩:GaussianInt)=Complex.I := by simp [GaussianInt.toComplex_def']
  cases start with
  | false =>
    change inputFunction p 1 = _
    have hh := circleInput_coordinate p hp hb 1 1 (by simp) (by norm_num)
    rw [← hh]
    simp only [circleInput,endpointRaw,Bool.false_eq_true,ite_false,ite_true,KernelPoint.complexPair,
      Packed.kernelPolynomial,eval₂_add,eval₂_mul,eval₂_C,hI,
      scalarPolynomial_eval_one,readIntegers_eq_offsetDigits,one_pow,div_one]
    ring
  | true =>
    change inputFunction p 0 = _
    have hh := circleInput_coordinate p hp hb 0 (-1) (by simp) (by norm_num)
    rw [← hh]
    simp only [circleInput,endpointRaw,Bool.false_eq_true,ite_false,ite_true,KernelPoint.complexPair,
      Packed.kernelPolynomial,eval₂_add,eval₂_mul,eval₂_C,hI,
      scalarPolynomial_eval_neg_one,readIntegers_eq_offsetDigits,
      Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [div_eq_mul_inv _ ((-1:ℂ)^p.pole),← inv_pow]
    simp only [inv_neg_one]
    ring

#print axioms inputFunction_endpoint
end G239
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
