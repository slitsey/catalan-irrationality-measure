module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Det
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Moves
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Polynomial
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Evaluation

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # Piece 6, first half: the determinant of the design -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace Beta

/-- **Piece 6a.** The Catalan polynomial is the determinant at `t = 1`, `k = -5`. -/
theorem eval_deltaPoly_eq {P : Parameters} (hP : Admissible P) {j : ℕ} (hj : 0 < j) (z : ℂ) :
    ((deltaPoly P j).map (algebraMap ℚ ℂ)).eval z = E P j 1 (-5) (z - (OAI.InternalCatalan.catalan : ℂ)) := by
  exact eval_deltaPoly_eq_proof hP hj z

/-- **Piece 6b.** The determinant is a polynomial in `t`, `k` and `d`. -/
theorem E_poly {P : Parameters} (hP : Admissible P) (j : ℕ) :
    ∃ p : MvPolynomial (Fin 3) ℂ, (∀ i, p.degreeOf i ≤ P.n0 * j) ∧ ∀ t k d, MvPolynomial.eval ![t, k, d] p = E P j t k d := by
  exact E_poly_proof hP j

/-- **Piece 6c.** The steps lead from size `j` to size `j + 1`. -/
theorem tuple_next {P : Parameters} (hP : Admissible P) (j : ℕ) : tuple P j (word P).length = tuple P (j + 1) 0 := by
  exact tuple_next_proof hP j

#print axioms eval_deltaPoly_eq
#print axioms E_poly
#print axioms tuple_next

end Beta

end CatalanCore.Uniform.Decay.Machine.RH



