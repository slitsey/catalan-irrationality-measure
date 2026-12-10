module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticRootCheck
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.WeightedHalfArithmetic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

structure QuadraticRootResult where
  corrected : Jet
  checked : Bool

def quadraticRootPrepare (bases : Powers) (width scale limit : ℕ) (coeffs : List Jet)
    (input : RootInput) (refined errorDen : ℕ) : QuadraticRootResult :=
  let o := sharpOperations 8 bases width scale limit
  let U := Jet.constant 8 bases scale (Poly.input width input.approximation ⟨1,0,0,1⟩)
  let J := Jet.constant 8 bases scale (Poly.input width input.inverse ⟨1,0,0,1⟩)
  let terms := quadraticRootTerms o coeffs U J
  let V := o.add U (o.neg (terms.getD 0 (o.integer 0)))
  ⟨V,input.approximation.valid && input.inverse.valid &&
    input.approximation.bits==0 && input.inverse.bits==0 &&
    quadraticRootCondition scale input.radiusDenominator input.inverseDenominator refined errorDen terms⟩

def quadraticHeightCheck (bases : Powers) (width scale limit n : ℕ) (d : Normalized)
    (params : ParameterJets) (a b : Poly) (input0 input2 input3 : RootInput)
    (refined errorDen heightNum heightDen : ℕ) : Bool :=
  let o := sharpOperations 8 bases width scale limit
  let A := Jet.constant 8 bases scale a
  let B := Jet.constant 8 bases scale b
  let cs := Program.sourceCoefficients o (normalizedJets bases scale d)
    params.v0 params.v1 params.v2 params.v3
  let trans := quadraticTransformed o cs A B params.w params.yw
  let regular := quadraticRegular o cs A B params.w
  let R0 := quadraticRootPrepare bases width scale limit trans input0 refined errorDen
  let R2 := quadraticRootPrepare bases width scale limit regular input2 refined errorDen
  let R3 := quadraticRootPrepare bases width scale limit trans input3 refined errorDen
  let dt := quadraticDerivative o A B params.w
  let left := o.mul (o.add (o.add params.yw (o.mul o.coordinate R0.corrected)) (o.neg R2.corrected)) dt
  let right := o.mul (o.add (o.add params.yw (o.mul o.coordinate R3.corrected)) (o.neg R2.corrected)) dt
  let centre := weightedHalfUpper false bases width scale left.centre+
    weightedHalfUpper true bases width scale right.centre
  let linear := (List.zipWith (joinedHalfAbsUpper bases width scale) left.first right.first).sum
  let remainder := upperQuotient (left.bounds.remainder+right.bounds.remainder) 2
  let rootError := upperQuotient (5*jetTotalBound dt) (4*errorDen)
  let bound := centre+(linear : ℤ)+(remainder : ℤ)+(rootError : ℤ)
  R0.checked && R2.checked && R3.checked && left.fineCheck width && right.fineCheck width &&
    decide (0<scale ∧ 0<errorDen ∧ 0<heightDen ∧
      (n : ℤ)*bound*(heightDen : ℤ)<(heightNum : ℤ)*(scale : ℤ))

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
