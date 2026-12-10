module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffinePolynomial

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open AffinePolynomial

def affineCoordinatePolynomials (S δ : ℤ) (centre slopes : List ℤ) : List Poly :=
  (centre.zip (S::slopes)).map (fun (c,l) => [c*S,δ*l])

def affineResiduals (S δ : ℤ) (centre slopes : List ℤ) (D : ℕ)
    (equations : List ListPolynomial.Poly) (matrix : List (List ℤ)) : List Poly :=
  let table := (affineCoordinatePolynomials S δ centre slopes).map (fun p => powers p (D+1) [1])
  let denPowers := integerPowers (S*S) (D+1) 1
  let vals := equations.map (substitute D table denPowers)
  matrix.map (fun row => linearCombination row vals)

def affineResidualCheck (S δ : ℤ) (centre slopes : List ℤ) (D εden : ℕ)
    (equations : List ListPolynomial.Poly) (matrix : List (List ℤ)) : Bool :=
  decide (0<S ∧ 0<δ ∧ 0<εden ∧ slopes.length+1=centre.length ∧ equations.length=slopes.length ∧
    matrix.length=slopes.length) &&
  matrix.all (fun row => row.length==slopes.length) &&
  slopes.all (fun l => decide (l.natAbs≤5*S.natAbs)) &&
  equations.all (fun p => p.all (fun t => decide (t.2.length=centre.length ∧ t.2.sum≤D))) &&
  (affineResiduals S δ centre slopes D equations matrix).all
    (fun p => decide ((mass p : ℤ)*εden*10≤9*S^(2*D+1)))

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
