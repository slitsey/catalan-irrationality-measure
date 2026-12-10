module

public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.AffinePolynomial

abbrev Poly := List ℤ

def add : Poly → Poly → Poly
  | [], q => q
  | a::p, q => match q with
    | [] => a::p
    | b::q => (a+b)::add p q

def scale (a : ℤ) (p : Poly) : Poly :=
  if a=0 then [] else p.map (fun b => a*b)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => add (scale a q) (0::mul p q)

def powers (p : Poly) : ℕ → Poly → List Poly
  | 0, _ => []
  | n+1, v => v::powers p n (mul p v)

def integerPowers (a : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, v => v::integerPowers a n (a*v)

def product : List ℕ → List (List Poly) → Poly
  | [], _ => [1]
  | e::es, table => match table with
    | [] => []
    | row::rows => if e=0 then product es rows else mul row[e]! (product es rows)

def substitute (D : ℕ) (table : List (List Poly)) (denPowers : List ℤ) :
    ListPolynomial.Poly → Poly
  | [] => []
  | (a,es)::terms => add (scale (a*denPowers[D-es.sum]!) (product es table))
      (substitute D table denPowers terms)

def linearCombination : List ℤ → List Poly → Poly
  | [], _ => []
  | a::as, ps => match ps with
    | [] => []
    | p::ps => add (scale a p) (linearCombination as ps)

def mass : Poly → ℕ
  | [] => 0
  | a::p => a.natAbs+mass p

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.AffinePolynomial
