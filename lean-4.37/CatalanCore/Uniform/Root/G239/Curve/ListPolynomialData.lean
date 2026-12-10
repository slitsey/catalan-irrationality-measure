module

public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

def derivative (p : Poly) (j : ℕ) : Poly :=
  p.filterMap (fun (a,es) => if es[j]! = 0 then none else
    some (a * (es[j]! : ℤ), es.set j (es[j]!-1)))

def densePolynomial : List ℤ → List (List ℕ) → Poly
  | [], _ => []
  | a :: coefficients, basis => match basis with
    | [] => []
    | es :: rest => if a=0 then densePolynomial coefficients rest
      else (a,es) :: densePolynomial coefficients rest

end CatalanCore.Uniform.Root.G239.Curve.ListPolynomial
