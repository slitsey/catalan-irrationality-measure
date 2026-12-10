module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightPositive
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct Polynomial

theorem inputFunction_re_hasDerivAt (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0) (s : ℝ) :
    HasDerivAt (fun x => (inputFunction p x).re)
      ((realPowerPolynomial (chebyshevPower (positiveChebyshev p))).derivative.eval s/
        (2*(unitScale:ℝ))) s := by
  have he : (fun x => (inputFunction p x).re)=fun x =>
      (realPowerPolynomial (chebyshevPower (positiveChebyshev p))).eval x/(2*(unitScale:ℝ)) :=
    funext (inputFunction_real p hp hb)
  rw [he]
  exact (Polynomial.hasDerivAt _ s).div_const _

theorem inputFunction_re_deriv (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0) (s : ℝ) :
    deriv (fun x => (inputFunction p x).re) s=
      (realPowerPolynomial (chebyshevPower (positiveChebyshev p))).derivative.eval s/(2*(unitScale:ℝ)) :=
  (inputFunction_re_hasDerivAt p hp hb s).deriv

theorem activeHeight_hasDerivAt (s : ℝ) : HasDerivAt activeHeight
    ((realPowerPolynomial (chebyshevPower (positiveChebyshev activeHeightInput))).derivative.eval s/
      (2*(unitScale:ℝ))) s :=
  inputFunction_re_hasDerivAt activeHeightInput (bernsteinCheck_valid _ _ _ _ activeBernstein_checked) rfl s

theorem inactiveHeight_hasDerivAt (s : ℝ) : HasDerivAt inactiveHeight
    ((realPowerPolynomial (chebyshevPower (positiveChebyshev inactiveHeightInput))).derivative.eval s/
      (2*(unitScale:ℝ))) s :=
  inputFunction_re_hasDerivAt inactiveHeightInput (bernsteinCheck_valid _ _ _ _ inactiveBernstein_checked) rfl s

#print axioms activeHeight_hasDerivAt
#print axioms inactiveHeight_hasDerivAt
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
