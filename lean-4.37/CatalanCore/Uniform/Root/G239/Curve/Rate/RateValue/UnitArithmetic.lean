module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartSource
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.WholeArithmetic
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Jet
public import CatalanCore.Uniform.Root.G239.Curve.Loop.QuarticSource

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Arithmetic
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

structure Values where
  residual : Jet
  inverseDefect : Jet
  quadratic : Jet
  cubic : Jet
  quartic : Jet

structure Thresholds where
  residual : List (ℕ×ℕ)
  inverseDefect : List (ℕ×ℕ)
  quadratic : List (ℕ×ℕ)
  cubic : List (ℕ×ℕ)
  quartic : List (ℕ×ℕ)
  centreIntegral : ℤ×ℤ
  mainIntegral : ℤ×ℤ
  integralDenominator : ℕ

/-- A common source program for every physical sheet, with four affine directions. -/
def rootValues (n : ℕ) (bases : Powers) (width scale : ℕ)
    (d : NormalizedData Jet) (v : List Jet) (k : Fin 4)
    (anchor height : Poly) (power : ℕ) (approximation inverse : Kernel.Poly) : Values :=
  let o := Jet.operations n bases width scale
  let C := o.integer
  let cs := Program.sourceCoefficients o d (v.getD 0 (C 0)) (v.getD 1 (C 0))
    (v.getD 2 (C 0)) (v.getD 3 (C 0))
  let degree := if k=0 ∨ k=2 then 10 else 9
  let mark := if k=0 then o.neg d.a1 else if k=1 then
    o.neg (o.add (o.add (C 1) d.b1) d.b2) else C 0
  let hs := if k=3 then Source.corrected o d cs else Source.ordinary o cs mark degree
  let s := o.add o.coordinate (o.constant (1,0) ⟨1,0,0,0⟩)
  let Q := o.pow s power
  let T := o.pow (o.add (C 1) (o.neg s)) power
  let I := o.constant (0,1) ⟨0,0,0,0⟩
  let a := Jet.constant n bases scale anchor
  let h := Jet.constant n bases scale height
  let Z := o.add (o.mul a Q) (o.mul (o.mul I h) T)
  let Zi := o.add Z (o.mul I Q)
  let zp := Source.scalarPowers o Zi 8
  let qs := (Source.homogeneous o Z Q degree hs).zipIdx.map
    (fun (c,j) => o.mul c (zp.getD (2*j) (C 0)))
  let U := Jet.constant n bases scale (Poly.input width approximation ⟨1,0,0,1⟩)
  let J := Jet.constant n bases scale (Poly.input width inverse ⟨1,0,0,1⟩)
  let shifted := Program.shiftedQuartic o qs U
  ⟨o.mul J (shifted.getD 0 (C 0)),
    o.add (C 1) (o.neg (o.mul J (shifted.getD 1 (C 0)))),
    o.mul J (shifted.getD 2 (C 0)),o.mul J (shifted.getD 3 (C 0)),
    o.mul J (shifted.getD 4 (C 0))⟩

def jetCheck (bases : Powers) (width : ℕ) (p : Jet) (bounds : List (ℕ×ℕ)) : Bool :=
  let values := p.centre::p.first
  decide (values.length=bounds.length ∧ p.bounds.remainder=0) &&
    (values.zip bounds).all (fun (q,b) => q.boundCheck bases width q.readDepth b.1 b.2)

def integralWeight (bases : Powers) (width : ℕ) (height : Poly) (power : ℕ) : Poly :=
  let o := polyOperations bases width
  let s := o.add o.coordinate (o.constant (1,0) ⟨1,0,0,0⟩)
  o.mul (o.mul (o.constant (0,-(power:ℤ)) ⟨0,0,0,0⟩) height)
    (o.mul (o.pow s (power-1)) (o.pow (o.add (o.integer 1) (o.neg s)) (power-1)))

def unitCheck (n : ℕ) (bases : Powers) (width scale : ℕ)
    (d : NormalizedData Jet) (v : List Jet) (k : Fin 4)
    (anchor height : Poly) (power : ℕ) (approximation inverse : Kernel.Poly)
    (bounds : Thresholds) : Bool :=
  let values := rootValues n bases width scale d v k anchor height power approximation inverse
  let weight := integralWeight bases width height power
  let centre := ((Poly.input width approximation ⟨1,0,0,1⟩).add bases width
    values.residual.centre.neg).mul weight
  let main := (values.residual.first.getD 0 (Poly.constant (0,0))).neg.mul weight
  approximation.valid && inverse.valid &&
    jetCheck bases width values.residual bounds.residual &&
    jetCheck bases width values.inverseDefect bounds.inverseDefect &&
    jetCheck bases width values.quadratic bounds.quadratic &&
    jetCheck bases width values.cubic bounds.cubic &&
    jetCheck bases width values.quartic bounds.quartic &&
    Whole.boundsCheck bases width scale centre bounds.centreIntegral.1 bounds.centreIntegral.2
      bounds.integralDenominator &&
    Whole.boundsCheck bases width scale main bounds.mainIntegral.1 bounds.mainIntegral.2
      bounds.integralDenominator

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Arithmetic

