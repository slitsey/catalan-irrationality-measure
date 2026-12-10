module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightResiduals.LaurentCoordinate
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightResiduals.DerivativeTransport

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.Direct.Packed

 theorem realDerivative_realizes (bases : Powers) (width scale : ℕ) (p : Kernel.Poly)
    (ha : bases.a=2) (hd : bases.d=scale) (hp : p.valid=true) (hpos : 0<p.pole)
    (hcheck : (realDerivative width p).2=true) :
    Realizes bases width (realDerivative width p).1
      (fun z => (((realPowerPolynomial (chebyshevPower (positiveChebyshev p))).derivative).map Complex.ofRealHom).eval
        (1/2+(z+z⁻¹)/4)/(2*(scale:ℂ))) := by
  let cs := readIntegers p.width p.count p.packed.1
  let qs := divideSquareMinusOne (skewCoefficients p.pole cs 0) 0 0
  let coeffs := (qs.take (p.count-2)).map (fun a => 4*a)
  have hp0 : p.pole≠0 := Nat.ne_of_gt hpos
  have hcount : p.count=2*p.pole+1 := (Packed.polyFacts_of_valid p hp).count_eq
  have hcs : cs.length=p.count := readIntegers_length _ _ _
  have hqs : qs.length=p.count := by simp only [qs,divideSquareMinusOne_length,skewCoefficients_length,hcs]
  have hcoeff : coeffs.length≤2*(p.pole-1)+1 := by
    simp only [coeffs,List.length_map,List.length_take,hqs]
    omega
  have henc := scalar_encodes width (p.pole-1) coeffs ⟨1,0,0,1⟩ hcoeff
  have henc' : Encodes width (realDerivative width p).1 (Packed.scalarPolynomial coeffs) := by
    simpa only [realDerivative,hp0,↓reduceIte,cs,qs,coeffs] using henc
  have hdrop : qs.drop (cs.length-2)=[0,0] := by
    have hh : decide (qs.drop (p.count-2)=[0,0])=true := by
      simpa only [realDerivative,hp0,↓reduceIte,cs,qs,coeffs] using hcheck
    simpa only [hcs] using of_decide_eq_true hh
  have hdivInt := checked_skew_division p.pole cs hdrop
  let H := (hornerPolynomial cs).map (Int.castRingHom ℂ)
  let Q := (hornerPolynomial (qs.take (p.count-2))).map (Int.castRingHom ℂ)
  let R := (realPowerPolynomial (chebyshevPower (positiveChebyshev p))).map Complex.ofRealHom
  have hdiv : X*H.derivative-C (p.pole:ℂ)*H=(X^2-1)*Q := by
    have hh := congrArg (Polynomial.map (Int.castRingHom ℂ)) hdivInt
    simpa [H,Q,qs,hcs,Polynomial.derivative_map] using hh
  have hcoord (z : ℂ) (hz : z≠0) : R.eval (1/2+(z+z⁻¹)/4)=H.eval z/z^p.pole := by
    rw [show R.eval (1/2+(z+z⁻¹)/4)=_ from realPower_laurent_coordinate p hp z hz]
    rw [scalarPolynomial_complex_eval]
  refine ⟨Packed.scalarPolynomial coeffs,henc',?_⟩
  intro z hz
  have hz0 : z≠0 := by intro hh; simpa [hh] using hz
  have htrans := laurent_derivative_transport H R Q p.pole hpos hcoord hdiv z hz0
  have hcP : (Packed.scalarPolynomial coeffs).eval₂ GaussianInt.toComplex z=4*Q.eval z := by
    rw [scalarPolynomial_complex_eval]
    have hh := congrArg (Polynomial.map (Int.castRingHom ℂ)) (intScale_polynomial 4 (qs.take (p.count-2)))
    change (hornerPolynomial coeffs).map (Int.castRingHom ℂ)=_ at hh
    rw [hh]
    simp [Q]
  have hden : ((realDerivative width p).1).denominator.value bases=2*scale := by
    simp [realDerivative,hp0,Powers.value,ha,hd]
  have hpole : ((realDerivative width p).1).pole=p.pole-1 := by simp [realDerivative,hp0]
  change _= (Packed.scalarPolynomial coeffs).eval₂ GaussianInt.toComplex z/
    (((realDerivative width p).1).denominator.value bases:ℂ)/z^((realDerivative width p).1).pole
  rw [hden,hpole,hcP]
  have hm : ((realPowerPolynomial (chebyshevPower (positiveChebyshev p))).derivative.map Complex.ofRealHom)=R.derivative := by
    simp only [R,Polynomial.derivative_map]
  rw [hm]
  dsimp only
  rw [htrans]
  push_cast
  ring

#print axioms realDerivative_realizes
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals


