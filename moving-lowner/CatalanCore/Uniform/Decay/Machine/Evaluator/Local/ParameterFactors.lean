module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.ParameterProduct
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.EvaluatorSparse
/-- Share the exponent scan between the point coefficient and its box majorant. -/
def parameterFactors {n : ℕ} (x w : Fin n → ℚ) (e : Fin n → ℕ) : ℚ×ℚ :=
  (List.finRange n).foldr (fun k r => if e k=0 then r else
    (x k^e k*r.1,(|x k|+w k)^e k*r.2)) (1,1)
private theorem factors_fold {n : ℕ} (x w : Fin n → ℚ) (e : Fin n → ℕ) (xs : List (Fin n)) :
    xs.foldr (fun k r => if e k=0 then r else (x k^e k*r.1,(|x k|+w k)^e k*r.2)) (1,1) =
      (xs.foldr (fun k r => if e k=0 then r else x k^e k*r) 1,
       xs.foldr (fun k r => if e k=0 then r else (|x k|+w k)^e k*r) 1) := by
  induction xs with
  | nil => rfl
  | cons k xs ih => by_cases h : e k=0 <;> simp [h,ih]
theorem parameterFactors_fst {n : ℕ} (x w : Fin n → ℚ) (e : Fin n → ℕ) :
    (parameterFactors x w e).1=parameterProduct x e := by
  simp only [parameterFactors,factors_fold,parameterProduct]
theorem parameterFactors_snd {n : ℕ} (x w : Fin n → ℚ) (e : Fin n → ℕ) :
    (parameterFactors x w e).2=parameterProduct (fun k => |x k|+w k) e := by
  simp only [parameterFactors,factors_fold,parameterProduct]
theorem abs_parameterProduct {n : ℕ} (x : Fin n → ℚ) (e : Fin n → ℕ) :
    |parameterProduct x e|=parameterProduct (fun k => |x k|) e := by
  rw [parameterProduct_eq,parameterProduct_eq,Finset.abs_prod]
  simp only [abs_pow]
theorem parameterProduct_empty (x : Fin 0 → ℚ) (e : Fin 0 → ℕ) : parameterProduct x e=1 := rfl
end CatalanCore.Uniform.Decay.Machine.EvaluatorSparse
