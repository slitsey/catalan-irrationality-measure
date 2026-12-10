module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HalfArithmetic
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootCheck
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightCheck

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

/-- One correction, its root error and its half-integral; all products are computed. -/
def correctionComponentCheck (bases : Powers) (width scale n : ℕ) (d : Normalized)
    (params : ParameterJets) (input : RootInput) (errorDen : ℕ) (num : ℤ) (den : ℕ) : Bool :=
  let o := Jet.operations 8 bases width scale
  let cs := Program.sourceCoefficients o (normalizedJets bases scale d)
    params.v0 params.v1 params.v2 params.v3
  let coeffs := if input.transformed then Program.transformedCoefficients o cs params.w params.yw
    else Program.regularCoefficients o cs params.w
  let U := Jet.constant 8 bases scale (Poly.input width input.approximation ⟨1,0,0,1⟩)
  let J := Jet.constant 8 bases scale (Poly.input width input.inverse ⟨1,0,0,1⟩)
  let shifted := Program.shiftedQuartic o coeffs U
  let z := o.integer 0
  let A := o.normalize (o.mul J (shifted.getD 0 z))
  let B := o.add (o.integer 1) (o.neg (o.mul J (shifted.getD 1 z)))
  let C := o.mul J (shifted.getD 2 z)
  let D := o.mul J (shifted.getD 3 z)
  let E := o.mul J (shifted.getD 4 z)
  let b := B.fineBound bases width scale
  let c := C.coarseBound bases width scale
  let dd := D.coarseBound bases width scale
  let e := E.coarseBound bases width scale
  let r := input.radiusDenominator
  let V := o.add U (o.neg A)
  let dt := o.normalize (Program.cubicDerivative o params.w)
  let F := o.mul (if input.transformed then o.neg (o.mul o.coordinate V)
    else o.add V (o.neg params.yw)) dt
  let integral := halfUpper bases width scale F.centre+
    ((F.first.map (halfAbsUpper bases width scale)).sum:ℕ)+
    (upperQuotient F.bounds.remainder 2:ℕ)
  input.approximation.valid && input.inverse.valid && A.fineCheck width && B.fineCheck width &&
    C.coarseCheck width && D.coarseCheck width && E.coarseCheck width && F.fineCheck width &&
    decide (0<scale ∧ 0<r ∧ 0<errorDen ∧ 0<den ∧
      errorDen*(b*r^3+c*r^2+dd*r+e)≤scale*r^4 ∧
      (n:ℤ)*integral*(den:ℤ)≤num*(scale:ℤ))

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
