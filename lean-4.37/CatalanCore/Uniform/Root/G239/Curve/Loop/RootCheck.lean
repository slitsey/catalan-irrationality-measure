module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Jet
public import CatalanCore.Uniform.Root.G239.Curve.Loop.QuarticSource

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

structure RootInput where
  approximation : Kernel.Poly
  inverse : Kernel.Poly
  radiusDenominator : ℕ
  inverseDenominator : ℕ
  transformed : Bool

structure ParameterJets where
  v0 : Jet
  v1 : Jet
  v2 : Jet
  v3 : Jet
  w : Jet
  yw : Jet

def parameterJets (bases : Powers) (width scale : ℕ) (coords : List ℤ) (delta : ℕ) : ParameterJets :=
  let den : Powers := ⟨0,0,0,1⟩
  let radius := Poly.constant ((5*delta:ℕ),0) den
  let imaginaryRadius := Poly.constant (0,(5*delta:ℕ)) den
  let centre := fun i => Poly.constant (coords[i]!,0) den
  let varAt := fun i j => Jet.variable 8 bases scale (centre i) radius j
  let w := Jet.variable 8 bases scale (Poly.constant (coords[6]!,coords[7]!) den) radius 4
  let wi := Jet.variable 8 bases scale (Poly.constant (0,0)) imaginaryRadius 5
  let yw := Jet.variable 8 bases scale (Poly.constant (coords[8]!,coords[9]!) den) radius 6
  let ywi := Jet.variable 8 bases scale (Poly.constant (0,0)) imaginaryRadius 7
  ⟨Jet.variable 8 bases scale (centre 0) (Poly.constant ((delta:ℕ),0) den) 0,
    varAt 1 1,varAt 2 2,varAt 3 3,w.add bases width wi,yw.add bases width ywi⟩

def normalizedJets (bases : Powers) (scale : ℕ) (d : Normalized) : NormalizedData Jet :=
  let C := Jet.constant 8 bases scale
  ⟨C d.a1,C d.a2,C d.a3,C d.b1,C d.b2⟩

/-- One check for any of the three quartic sheets, with uniform K=1/2. -/
def rootCheck (bases : Powers) (width scale : ℕ) (d : Normalized) (params : ParameterJets)
    (input : RootInput) : Bool :=
  let o := Jet.operations 8 bases width scale
  let cs := Program.sourceCoefficients o (normalizedJets bases scale d)
    params.v0 params.v1 params.v2 params.v3
  let coeffs := if input.transformed then Program.transformedCoefficients o cs params.w params.yw
    else Program.regularCoefficients o cs params.w
  let U := Jet.constant 8 bases scale (Poly.input width input.approximation ⟨1,0,0,1⟩)
  let J := Jet.constant 8 bases scale (Poly.input width input.inverse ⟨1,0,0,1⟩)
  let shifted := Program.shiftedQuartic o coeffs U
  let z := o.integer 0
  let A := o.mul J (shifted.getD 0 z)
  let B := o.add (o.integer 1) (o.neg (o.mul J (shifted.getD 1 z)))
  let C := o.mul J (shifted.getD 2 z)
  let D := o.mul J (shifted.getD 3 z)
  let E := o.mul J (shifted.getD 4 z)
  let a := A.fineBound bases width scale
  let b := B.fineBound bases width scale
  let c := C.coarseBound bases width scale
  let d := D.coarseBound bases width scale
  let e := E.coarseBound bases width scale
  let r := input.radiusDenominator
  let k := input.inverseDenominator
  input.approximation.valid && input.inverse.valid &&
    A.fineCheck width && B.fineCheck width && C.coarseCheck width &&
    D.coarseCheck width && E.coarseCheck width &&
    decide (0<scale ∧ 0<r ∧ 1<k ∧ k*b≤scale ∧
      2*r*k*a<(k-1)*scale ∧
      2*k*(2*c*r^2+3*d*r+4*e)≤(k-1)*scale*r^3)

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
