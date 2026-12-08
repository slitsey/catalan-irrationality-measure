module

public import CatalanCore.Uniform.Decay.Class.CurveSignRealSturm
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Class.CurveSign

open CatalanCore.Uniform.Decay.CurveSign

/-- Interpret the same rational sparse syntax on a complex marked curve.
A distinguished parameter can represent the exact imaginary unit. -/
noncomputable def closedFormSpecialize {n : ℕ} (parameter : Fin n → ℂ)
    (p : SturmPolynomialExpr n) : Polynomial ℂ :=
  CandidatePolynomial.eval (Polynomial.C.comp (Rat.castHom ℂ))
    (fun i : CandidateKept n => i.elim Polynomial.X (fun j => Polynomial.C (parameter j))) p

/-- Zero-check a polynomial identity modulo the named normalization and
branch equations. The multipliers are polynomial, and are checked by exact
rational normalization before any parameter values are interpreted. -/
def closedFormEquationCombination {n : ℕ}
    (equations multipliers : List (SturmPolynomialExpr n)) : SturmPolynomialExpr n :=
  CandidatePolynomial.sum ((equations.zip multipliers).map (fun pair => CandidatePolynomial.mul pair.1 pair.2))

def checkClosedFormPolynomialIdentity {n : ℕ} (lhs rhs : SturmPolynomialExpr n)
    (equations multipliers : List (SturmPolynomialExpr n)) : Bool :=
  decide (equations.length = multipliers.length) &&
    sturmSparseEqCheck lhs (rhs ++ closedFormEquationCombination equations multipliers)

theorem checkClosedFormPolynomialIdentity_sound {n : ℕ} {lhs rhs : SturmPolynomialExpr n}
    {equations multipliers : List (SturmPolynomialExpr n)}
    (accepted : checkClosedFormPolynomialIdentity lhs rhs equations multipliers = true)
    (parameter : Fin n → ℂ)
    (equationValues : ∀ p ∈ equations, closedFormSpecialize parameter p = 0) :
    closedFormSpecialize parameter lhs = closedFormSpecialize parameter rhs := by
  simp only [checkClosedFormPolynomialIdentity, Bool.and_eq_true] at accepted
  have equality :
      closedFormSpecialize parameter lhs =
        closedFormSpecialize parameter (rhs ++ closedFormEquationCombination equations multipliers) :=
    CandidatePolynomial.eval_eq_of_normalize_difference _ _ _ _ (List.isEmpty_iff.mp accepted.2)
  have combination : closedFormSpecialize parameter (closedFormEquationCombination equations multipliers) = 0 := by
    unfold closedFormSpecialize closedFormEquationCombination
    rw [CandidatePolynomial.eval_sum]
    apply List.sum_eq_zero
    intro value hv
    obtain ⟨product, hproduct, rfl⟩ := List.mem_map.mp hv
    obtain ⟨⟨lhsEq, rhsEq⟩, inZip, rfl⟩ := List.mem_map.mp hproduct
    rw [CandidatePolynomial.eval_mul]
    have h := equationValues lhsEq (List.of_mem_zip inZip).1
    change closedFormSpecialize parameter lhsEq * closedFormSpecialize parameter rhsEq = 0
    rw [h, zero_mul]
  rw [show closedFormSpecialize parameter (rhs ++ closedFormEquationCombination equations multipliers) =
    closedFormSpecialize parameter rhs + closedFormSpecialize parameter (closedFormEquationCombination equations multipliers)
    by simp [closedFormSpecialize, CandidatePolynomial.eval], combination, add_zero] at equality
  exact equality

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.checkClosedFormPolynomialIdentity_sound
