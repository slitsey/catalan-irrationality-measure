module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartCorrectedRelation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def chartCoefficients {A : Type*} (o : Operations A) (d : NormalizedData A) (v : List A)
    (k : Fin 4) (anchor height : A) (power : ℕ) : List A :=
  let C := o.integer
  let cs := Program.sourceCoefficients o d (v.getD 0 (C 0)) (v.getD 1 (C 0))
    (v.getD 2 (C 0)) (v.getD 3 (C 0))
  let degree := if k=0 ∨ k=2 then 10 else 9
  let mark := if k=0 then o.neg d.a1 else if k=1 then
    o.neg (o.add (o.add (C 1) d.b1) d.b2) else C 0
  let hs := if k=3 then corrected o d cs else ordinary o cs mark degree
  let s := o.add o.coordinate (o.constant (1,0) ⟨1,0,0,0⟩)
  let Q := o.pow s power
  let T := o.pow (o.add (C 1) (o.neg s)) power
  let I := o.constant (0,1) ⟨0,0,0,0⟩
  let Z := o.add (o.mul anchor Q) (o.mul (o.mul I height) T)
  let Zi := o.add Z (o.mul I Q)
  let zp := scalarPowers o Zi 8
  (homogeneous o Z Q degree hs).zipIdx.map
    (fun (c,j) => o.mul c (zp.getD (2*j) (C 0)))

def chartTerms {A : Type*} (o : Operations A) (d : NormalizedData A) (v : List A)
    (k : Fin 4) (anchor height : A) (power : ℕ) (U J : A) : List A :=
  let shifted := Program.shiftedQuartic o (chartCoefficients o d v k anchor height power) U
  let C := o.integer
  [o.mul J (shifted.getD 0 (C 0)),o.add (C 1) (o.neg (o.mul J (shifted.getD 1 (C 0)))),
    o.mul J (shifted.getD 2 (C 0)),o.mul J (shifted.getD 3 (C 0)),o.mul J (shifted.getD 4 (C 0))]

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source

