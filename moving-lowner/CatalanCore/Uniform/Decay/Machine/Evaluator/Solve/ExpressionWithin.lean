module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.ExpressionDerivative

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Expr

/-- The same exact expression differential on a closed parameter box, including its faces. -/
theorem hasFDerivWithinAt_value {n m : ℕ} (e : Expr n m)
    {v : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ} {U : Set (Fin n → ℝ)}
    {D : Fin m → ((Fin n → ℝ) →L[ℝ] ℝ)}
    (hv : ∀ s, HasFDerivWithinAt (fun u => v u s) (D s) U x) :
    HasFDerivWithinAt (fun u => e.value u (v u)) (e.linear x (v x) D) U x := by
  induction e with
  | const c => exact (hasFDerivAt_const (𝕜 := ℝ) (c : ℝ) x).hasFDerivWithinAt
  | param i => exact (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivWithinAt
  | integral s => exact hv s
  | add a b ha hb => simpa only [value, linear, Pi.add_def] using ha.add hb
  | mul a b ha hb => simpa only [value, linear, Pi.mul_def] using ha.mul hb
  | neg a ha => simpa only [value, linear, Pi.neg_def] using ha.neg

end CatalanCore.Uniform.Decay.Machine.SolveAux.Expr
