module

public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

abbrev Bounds := ℤ × ℤ

def intervalDot : List ℤ → List Bounds → Bounds
  | [], _ => (0,0)
  | a :: coefficients, bounds => match bounds with
    | [] => (0,0)
    | b :: bs =>
      let tail := intervalDot coefficients bs
      if 0 ≤ a then (a*b.1+tail.1,a*b.2+tail.2)
      else (a*b.2+tail.1,a*b.1+tail.2)

def dot : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | a :: coefficients, values => match values with
    | [] => 0
    | b :: bs => a*b + dot coefficients bs

def magnitude (b : Bounds) : ℕ := max b.1.natAbs b.2.natAbs

def errorMass (coefficients : List ℤ) : List (ℤ × List Bounds) → ℕ
  | [] => 0
  | (identity, column) :: rest =>
    let b := intervalDot coefficients column
    magnitude (identity-b.2,identity-b.1) + errorMass coefficients rest

def rowCheck (S delta radiusMultiplier qNum qDen : ℤ)
    (coefficients : List ℤ) (columns : List (ℤ × List Bounds))
    (centre parameter : List Bounds) : Bool :=
  let row := (errorMass coefficients columns : ℤ)
  let f := (magnitude (intervalDot coefficients centre) : ℤ)
  let slope := (magnitude (intervalDot coefficients parameter) : ℤ)
  0 < S && 0 < delta && 0 < radiusMultiplier && 0 ≤ qNum && qNum < qDen &&
    qDen*row ≤ qNum*S*S &&
    f*S + slope*delta + row*radiusMultiplier*delta < radiusMultiplier*delta*S*S

def matrixProduct (a columns : List (List ℤ)) : List (List ℤ) :=
  a.map (fun row => columns.map (dot row))

def columnsOf (n : ℕ) (a : List (List ℤ)) : List (List ℤ) :=
  (List.range n).map (fun j => a.map (fun row => row[j]!))

def boundsLiteral : List ℤ → Bounds
  | a :: b :: _ => (a,b)
  | _ => (0,0)

def jacobianColumns (n : ℕ) (delta : ℤ) (bounds : List Bounds) (masses : List ℤ) :
    List (List Bounds) :=
  (List.range n).map (fun j => (List.range n).map (fun k =>
    let index := n+(n+1)*k+(j+1)
    let b := bounds[index]!
    let variation := delta*masses[index]!
    (b.1-variation,b.2+variation)))

def parameterColumn (n : ℕ) (bounds : List Bounds) : List Bounds :=
  (List.range n).map (fun k => bounds[n+(n+1)*k]!)

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
