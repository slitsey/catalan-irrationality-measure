module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticProgram
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.SharpOperations
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootCheck

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def quadraticRootTerms {A : Type*} (o : Operations A) (coeffs : List A) (U J : A) : List A :=
  let shifted := Program.shiftedQuartic o coeffs U
  let z := o.integer 0
  [o.normalize (o.mul J (shifted.getD 0 z)),
    o.add (o.integer 1) (o.neg (o.mul J (o.normalize (shifted.getD 1 z)))),
    o.mul J (shifted.getD 2 z),o.mul J (shifted.getD 3 z),o.mul J (shifted.getD 4 z)]

def jetTotalBound (p : Jet) : ℕ := p.bounds.centre+p.bounds.linear+p.bounds.remainder

def quadraticRootCondition (scale r k refined errorDen : ℕ) (terms : List Jet) : Bool :=
  let z := Jet.constant 8 ⟨1,1,1,1⟩ 1 (Poly.constant (0,0))
  let a := jetTotalBound (terms.getD 0 z)
  let b := jetTotalBound (terms.getD 1 z)
  let c := jetTotalBound (terms.getD 2 z)
  let d := jetTotalBound (terms.getD 3 z)
  let e := jetTotalBound (terms.getD 4 z)
  decide (0<scale ∧ 0<r ∧ 1<k ∧ 0<refined ∧ 0<errorDen ∧
    k*b≤scale ∧ 2*r*k*a<(k-1)*scale ∧
    2*k*(2*c*r^2+3*d*r+4*e)≤(k-1)*scale*r^3 ∧
    2*refined*k*a<(k-1)*scale ∧
    errorDen*(b*refined^3+c*refined^2+d*refined+e)≤scale*refined^4)

def quadraticSheetCheck (bases : Powers) (width scale limit : ℕ) (coeffs : List Jet)
    (input : RootInput) (refined errorDen : ℕ) : Bool :=
  let o := sharpOperations 8 bases width scale limit
  let U := Jet.constant 8 bases scale (Poly.input width input.approximation ⟨1,0,0,1⟩)
  let J := Jet.constant 8 bases scale (Poly.input width input.inverse ⟨1,0,0,1⟩)
  input.approximation.valid && input.inverse.valid &&
    quadraticRootCondition scale input.radiusDenominator input.inverseDenominator refined errorDen
      (quadraticRootTerms o coeffs U J)

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
