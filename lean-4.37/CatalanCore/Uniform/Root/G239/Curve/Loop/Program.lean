module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Scale
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

/-- Direct arithmetic operations, with no expression tree or interpreter. -/
structure Operations (A : Type*) where
  constant : (ℤ×ℤ) → Powers → A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  coordinate : A
  normalize : A → A

def Operations.integer {A : Type*} (o : Operations A) (n : ℤ) : A := o.constant (n,0) ⟨0,0,0,0⟩
def Operations.pow {A : Type*} (o : Operations A) (a : A) : ℕ → A
  | 0 => o.integer 1
  | n+1 => o.mul (o.pow a n) a

structure NormalizedData (A : Type*) where
  a1 : A
  a2 : A
  a3 : A
  b1 : A
  b2 : A

namespace Program
variable {A : Type*}

def addLists (o : Operations A) : List A → List A → List A
  | [], q => q
  | a::p, q => match q with
    | [] => a::p
    | b::q => o.add a b :: addLists o p q

def scaleList (o : Operations A) (a : A) (p : List A) : List A := p.map (o.mul a)
def multiplyLists (o : Operations A) : List A → List A → List A
  | [], _ => []
  | a::p, q => addLists o (scaleList o a q) (o.integer 0::multiplyLists o p q)

def horner (o : Operations A) (t : A) : List A → A
  | [] => o.integer 0
  | c::cs => o.add c (o.mul t (horner o t cs))

def nodeTaylor (o : Operations A) (t node : A) : List A → A×A×A
  | [] => (o.integer 0,o.integer 0,o.integer 0)
  | c::cs =>
    let old := nodeTaylor o t node cs
    (o.add c (o.mul node old.1),o.add old.1 (o.mul node old.2.1),o.add old.2.1 (o.mul t old.2.2))

/-- The physical source is one program, used for centre values and first-order parameter bounds. -/
def sourceCoefficients (o : Operations A) (d : NormalizedData A) (v0 v1 v2 v3 : A) : List (List A) :=
  let add := o.add
  let mul := o.mul
  let neg := o.neg
  let pow := o.pow
  let C := o.integer
  let be := add (add (C 1) d.b1) d.b2
  let A0 := add (pow d.a3 2) (mul (C 2) (mul d.a3 d.b1))
  let A3 := add (mul (C 2) (mul d.a1 be)) (pow be 2)
  let A1 := add (add (add (add (mul (o.constant (1,0) ⟨1,0,0,0⟩) (pow d.a2 2))
    (neg (mul (C 2) (mul d.a2 d.b2)))) (neg A0)) (neg A3)) (neg v0)
  let B0 := mul (pow d.a3 2) d.b1
  let B4 := neg (mul d.a1 (pow be 2))
  let B1 := add (add (add (add (neg (mul (o.constant (1,0) ⟨1,0,0,0⟩)
    (mul (pow d.a2 2) d.b2))) (neg B0)) (neg B4)) (neg v1)) (neg v2)
  let C0 := add (add (neg (mul (add d.a2 (neg d.b2)) (pow d.a3 3)))
    (mul (add A1 A0) (pow d.a3 2))) (neg (mul (add B1 (mul (C 2) B0)) d.a3))
  let C2 := neg (add (add (mul (add d.a2 (neg d.b2)) (pow be 3))
    (mul (add v0 A3) (pow be 2))) (mul (add v2 (mul (C 2) B4)) be))
  let leA := multiplyLists o (multiplyLists o (([0,0,0,1]:List ℤ).map C) (([1,-2,1]:List ℤ).map C)) (([1,1]:List ℤ).map C)
  let leB := multiplyLists o (multiplyLists o (([0,0,1]:List ℤ).map C) (([-1,3,-3,1]:List ℤ).map C)) (([1,1]:List ℤ).map C)
  let g3 := addLists o (scaleList o (neg (add d.a2 (neg d.b2))) leA)
    (scaleList o (add (mul (C 2) d.a3) d.b1) leB)
  let result := [[C0,v3,C2],([B0,B1,v1,v2,B4].map neg),
    multiplyLists o (([0,-1,1]:List ℤ).map C) [A0,A1,v0,A3],
    g3,([0,0,0,-1,2,0,-2,1]:List ℤ).map C]
  result.map (fun row => row.map o.normalize)

def yTaylorCoefficients (o : Operations A) (ell : ℕ) (yw : A) : List (List A) → ℕ → List A
  | [], _ => []
  | row::rows, j =>
    let tail := yTaylorCoefficients o ell yw rows (j+1)
    if ell≤j then
      (addLists o (scaleList o (o.mul (o.integer (Nat.choose j ell)) (o.pow yw (j-ell))) row) tail).map o.normalize
    else tail

def cubicFactor (o : Operations A) (w : A) : A :=
  let x := o.coordinate
  o.normalize (o.add (o.add (o.constant (-16,-11) ⟨1,1,0,0⟩)
    (o.mul x (o.add (o.mul (o.integer (-4)) w) (o.constant (-9,0) ⟨1,1,0,0⟩))))
    (o.mul (o.pow x 2) (o.constant (3,22) ⟨0,1,0,0⟩)))

/-- Coefficients of the divided quartic, without a division at the node. -/
def transformedCoefficients (o : Operations A) (cs : List (List A)) (w yw : A) : List A :=
  let x := o.coordinate
  let T := cubicFactor o w
  let t := o.normalize (o.add w (o.mul x T))
  let h0 := yTaylorCoefficients o 0 yw cs 0
  let h1 := yTaylorCoefficients o 1 yw cs 0
  let h2 := yTaylorCoefficients o 2 yw cs 0
  let h3 := yTaylorCoefficients o 3 yw cs 0
  let h4 := yTaylorCoefficients o 4 yw cs 0
  let j0 := nodeTaylor o t w h0
  let j1 := nodeTaylor o t w h1
  let result := [o.mul (o.pow T 2) j0.2.2,
    o.mul T (o.add j1.2.1 (o.mul (o.mul x T) j1.2.2)),
    horner o t h2,o.mul x (horner o t h3),o.mul (o.pow x 2) (horner o t h4)]
  result.map o.normalize

def regularCoefficients (o : Operations A) (cs : List (List A)) (w : A) : List A :=
  let t := o.normalize (o.add w (o.mul o.coordinate (cubicFactor o w)))
  cs.map (fun row => o.normalize (horner o t row))

def shiftedQuartic (o : Operations A) (cs : List A) (u : A) : List A :=
  let z := o.integer 0
  let c1 := cs.getD 1 z
  let c2 := cs.getD 2 z
  let c3 := cs.getD 3 z
  let c4 := cs.getD 4 z
  [horner o u cs,
    o.add (o.add (o.add c1 (o.mul (o.integer 2) (o.mul c2 u)))
      (o.mul (o.integer 3) (o.mul c3 (o.pow u 2)))) (o.mul (o.integer 4) (o.mul c4 (o.pow u 3))),
    o.add (o.add c2 (o.mul (o.integer 3) (o.mul c3 u))) (o.mul (o.integer 6) (o.mul c4 (o.pow u 2))),
    o.add c3 (o.mul (o.integer 4) (o.mul c4 u)),c4]

def activeDerivative (o : Operations A) (d : NormalizedData A) (v0 v1 v2 v3 w yw u : A) : A :=
  let cs := transformedCoefficients o (sourceCoefficients o d v0 v1 v2 v3) w yw
  (shiftedQuartic o cs u).getD 1 (o.integer 0)
end Program
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
