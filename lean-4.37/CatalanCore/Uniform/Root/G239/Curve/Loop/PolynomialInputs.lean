module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightPositive
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightMidpoint
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct Polynomial
open scoped BigOperators

noncomputable def inputPolynomial (p : Kernel.Poly) : ℂ[X] :=
  C ((2*(unitScale:ℂ))⁻¹)*∑ i : Fin (2*p.pole+1),
    C (scaledCoefficient p.bits (Packed.kernelVector p i))*
      (Chebyshev.T ℂ ((((i.val:ℤ)-(p.pole:ℤ)).natAbs:ℤ))).comp (C 2*X-1)

theorem inputPolynomial_eval (p : Kernel.Poly) (s : ℝ) :
    (inputPolynomial p).eval (s:ℂ)=inputFunction p s := by
  simp only [inputPolynomial,eval_mul,eval_C,eval_finsetSum,eval_comp,eval_sub,eval_X,eval_one,
    inputFunction,Packed.kernelFunction,coefficientCurve,symmetricCurve,chebyshevOn,
    Rat.cast_zero,Rat.cast_one,sub_zero,div_one,Chebyshev.complex_ofReal_eval_T]
  have he : ((2*s-1:ℝ):ℂ)=2*(s:ℂ)-1 := by push_cast; rfl
  rw [he]
  ring

noncomputable def heightPolynomial (p : Kernel.Poly) : ℝ[X] :=
  C ((2*(unitScale:ℝ))⁻¹)*realPowerPolynomial (chebyshevPower (positiveChebyshev p))

theorem heightPolynomial_eval (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0) (s : ℝ) :
    (heightPolynomial p).eval s=(inputFunction p s).re := by
  rw [heightPolynomial,eval_mul,eval_C,inputFunction_real p hp hb]
  ring

theorem heightPolynomial_derivative_eval (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0) (s : ℝ) :
    (heightPolynomial p).derivative.eval s=deriv (fun x => (inputFunction p x).re) s := by
  have he : (fun x => (heightPolynomial p).eval x)=(fun x => (inputFunction p x).re) :=
    funext (heightPolynomial_eval p hp hb)
  have hh := (heightPolynomial p).hasDerivAt s
  rw [he] at hh
  exact hh.deriv.symm

noncomputable def activePolynomial : ℝ[X] := heightPolynomial activeHeightInput
noncomputable def inactivePolynomial : ℝ[X] := heightPolynomial inactiveHeightInput
noncomputable def activeCertificate : ℝ[X] := C (-4)*(X-C (1/2))^2*activePolynomial
noncomputable def inactiveCertificate : ℝ[X] := C (-4)*inactivePolynomial

theorem activePolynomial_eval (s : ℝ) : activePolynomial.eval s=activeHeight s :=
  heightPolynomial_eval _ (bernsteinCheck_valid _ _ _ _ activeBernstein_checked) rfl s

theorem inactivePolynomial_eval (s : ℝ) : inactivePolynomial.eval s=inactiveHeight s :=
  heightPolynomial_eval _ (bernsteinCheck_valid _ _ _ _ inactiveBernstein_checked) rfl s

theorem activeCertificate_eval (s : ℝ) : activeCertificate.eval s= -4*(s-1/2)^2*activeHeight s := by
  simp only [activeCertificate,eval_mul,eval_C,eval_pow,eval_sub,eval_X,activePolynomial_eval]

theorem inactiveCertificate_eval (s : ℝ) : inactiveCertificate.eval s= -4*inactiveHeight s := by
  simp only [inactiveCertificate,eval_mul,eval_C,inactivePolynomial_eval]

theorem activeCertificate_derivative (s : ℝ) :
    activeCertificate.derivative.eval s= -4*(2*(s-1/2)*activeHeight s+(s-1/2)^2*deriv activeHeight s) := by
  have hq : activePolynomial.derivative.eval s=deriv activeHeight s :=
    heightPolynomial_derivative_eval _ (bernsteinCheck_valid _ _ _ _ activeBernstein_checked) rfl s
  simp [activeCertificate,derivative_mul,derivative_pow,activePolynomial_eval,hq]
  ring

theorem inactiveCertificate_derivative (s : ℝ) :
    inactiveCertificate.derivative.eval s= -4*deriv inactiveHeight s := by
  have hq : inactivePolynomial.derivative.eval s=deriv inactiveHeight s :=
    heightPolynomial_derivative_eval _ (bernsteinCheck_valid _ _ _ _ inactiveBernstein_checked) rfl s
  simp [inactiveCertificate,derivative_mul,hq]

#print axioms inputPolynomial_eval
#print axioms activeCertificate_derivative
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
