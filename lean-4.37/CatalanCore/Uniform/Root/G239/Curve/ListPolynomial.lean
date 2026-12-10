module

public import Mathlib.Data.Int.Basic

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

abbrev Poly := List (ℤ × List ℕ)
abbrev Row := List (ℤ × ℕ)

/-- Structural recursion on the exponent list. No finite functions or products
are reduced by numerical certificates. -/
def productPowers : List ℕ → List (List ℤ) → ℤ
  | [], _ => 1
  | e :: es, table => match table with
    | [] => 0
    | powers :: rest => if e = 0 then productPowers es rest
      else powers[e]! * productPowers es rest

def weightedDegree : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | e :: es, weights => match weights with
    | [] => 0
    | w :: ws => e*w + weightedDegree es ws

def powerTable (C : List ℤ) (d : ℕ) : List (List ℤ) :=
  C.map (fun c => (List.range d).map (fun k => c^k))

def homogeneousTerm (coefficient : ℤ) (es : List ℕ)
    (centrePowers : List (List ℤ)) (scalePowers : List ℤ) (D : ℕ) : ℤ :=
  coefficient * productPowers es centrePowers * scalePowers[D-es.sum]!

def basisCheck (es : List ℕ) (lo mass : ℤ) (n D d : ℕ)
    (centrePowers boundPowers : List (List ℤ)) (scalePowers : List ℤ)
    (weights : List ℕ) : Bool :=
  let v := homogeneousTerm 1 es centrePowers scalePowers D
  es.length == n && es.all (fun e => e < d) && es.sum ≤ D &&
    lo * scalePowers[D-1]! ≤ v && v ≤ (lo+1)*scalePowers[D-1]! &&
    mass == (weightedDegree es weights : ℤ) * productPowers es boundPowers

def rowBounds : Row → List ℤ → ℤ × ℤ
  | [], _ => (0,0)
  | (a,k) :: terms, values =>
    let tail := rowBounds terms values
    let v := values[k]!
    if 0 ≤ a then (a*v+tail.1, a*(v+1)+tail.2)
    else (a*(v+1)+tail.1, a*v+tail.2)

def rowMass : Row → List ℤ → ℤ
  | [], _ => 0
  | (a,k) :: terms, masses => (a.natAbs : ℤ)*masses[k]! + rowMass terms masses

/-- Aligned coefficient lists avoid a linear table lookup for every term. -/
def denseBounds : List ℤ → List ℤ → ℤ × ℤ
  | [], _ => (0,0)
  | a :: coefficients, values => match values with
    | [] => (0,0)
    | v :: vs =>
      let tail := denseBounds coefficients vs
      if a = 0 then tail else
      if 0 ≤ a then (a*v+tail.1, a*(v+1)+tail.2)
      else (a*(v+1)+tail.1, a*v+tail.2)

def denseMass : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | a :: coefficients, masses => match masses with
    | [] => 0
    | m :: ms => if a = 0 then denseMass coefficients ms
      else (a.natAbs : ℤ)*m + denseMass coefficients ms

def expandRow (basis : List (List ℕ)) (r : Row) : Poly :=
  r.map (fun (a,k) => (a,basis[k]!))

end CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

