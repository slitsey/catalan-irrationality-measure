module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Params
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.EvaluatorSparse
/-- Skip both lookup and rational multiplication at every zero exponent. -/
def parameterProduct {n : ℕ} (x : Fin n → ℚ) (e : Fin n → ℕ) : ℚ :=
  (List.finRange n).foldr (fun k r => if e k=0 then r else x k ^ e k * r) 1
private theorem sparse_fold {n : ℕ} (x : Fin n → ℚ) (e : Fin n → ℕ) (xs : List (Fin n)) :
    xs.foldr (fun k r => if e k=0 then r else x k ^ e k * r) 1 =
      (xs.map (fun k => x k ^ e k)).prod := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    by_cases h : e k=0
    · simp [h,ih]
    · simp [h,ih]
theorem parameterProduct_eq {n : ℕ} (x : Fin n → ℚ) (e : Fin n → ℕ) :
    parameterProduct x e=∏ k, x k ^ e k := by
  rw [parameterProduct,sparse_fold,Fin.prod_univ_def]
end CatalanCore.Uniform.Decay.Machine.EvaluatorSparse
