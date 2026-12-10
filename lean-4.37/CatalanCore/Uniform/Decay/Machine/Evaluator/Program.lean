module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Core
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Correct
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Accurate
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Run

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine

theorem evaluate_correct {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) (I : ℚ × ℚ) (h : evaluate A lo hi p = some I) :
    ∀ x : Fin n → ℝ, (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) → ∀ y, A.IsBranch x y → A.Bounded x y →
      (I.1 : ℝ) ≤ (∫ t in Set.Ioo (0 : ℝ) 1, A.integrand x y t).re ∧ (∫ t in Set.Ioo (0 : ℝ) 1, A.integrand x y t).re ≤ I.2 := by
  exact ProgramAux.evaluate_correct_aux A lo hi p I h

theorem evaluate_accurate {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ) (hx : A.BoundedNear x) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Params, ∃ δ > (0 : ℝ), ∀ lo hi : Fin n → ℚ, (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i ∧ (hi i : ℝ) - lo i < δ) →
      ∃ I, evaluate A lo hi p = some I ∧ (I.2 : ℝ) - I.1 < ε := by
  exact ProgramAux.evaluate_accurate_aux A x hx ε hε

/-- The executable evaluator: test the first k settings and retain the narrowest success. -/
def evaluator : Evaluator :=
  ProgramAux.makeEvaluator
    (fun {_} A lo hi p I h => evaluate_correct A lo hi p I h)
    (fun {_} A x hx ε hε => evaluate_accurate A x hx ε hε)

#print axioms evaluate_correct
#print axioms evaluate_accurate
#print axioms evaluator

end CatalanCore.Uniform.Decay.Machine
