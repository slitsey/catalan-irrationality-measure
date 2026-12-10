module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Expression

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

namespace Expr

noncomputable def linear {n m : ℕ} : Expr n m → (Fin n → ℝ) → (Fin m → ℝ) →
    (Fin m → ((Fin n → ℝ) →L[ℝ] ℝ)) → ((Fin n → ℝ) →L[ℝ] ℝ)
  | .const _, _, _, _ => 0
  | .param i, _, _, _ => ContinuousLinearMap.proj i
  | .integral s, _, _, D => D s
  | .add a b, x, v, D => a.linear x v D + b.linear x v D
  | .mul a b, x, v, D => a.value x v • b.linear x v D + b.value x v • a.linear x v D
  | .neg a, x, v, D => -a.linear x v D

/-- The real differential of a polynomial expression in differentiable integral values. -/
theorem hasFDerivAt_value {n m : ℕ} (e : Expr n m)
    {v : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    {D : Fin m → ((Fin n → ℝ) →L[ℝ] ℝ)}
    (hv : ∀ s, HasFDerivAt (fun u => v u s) (D s) x) :
    HasFDerivAt (fun u => e.value u (v u)) (e.linear x (v x) D) x := by
  induction e with
  | const c => exact hasFDerivAt_const (𝕜 := ℝ) (c : ℝ) x
  | param i => exact (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt
  | integral s => exact hv s
  | add a b ha hb => simpa only [value, linear, Pi.add_def] using ha.add hb
  | mul a b ha hb => simpa only [value, linear, Pi.mul_def] using ha.mul hb
  | neg a ha => simpa only [value, linear, Pi.neg_def] using ha.neg

/-- Coordinate columns of the true differential are the forward AD values. -/
theorem linear_single {n m : ℕ} (e : Expr n m) (x : Fin n → ℝ) (v : Fin m → ℝ)
    (D : Fin m → ((Fin n → ℝ) →L[ℝ] ℝ)) (k : Fin n) :
    e.linear x v D (Pi.single k 1) = e.column x v (fun s j => D s (Pi.single j 1)) k := by
  induction e with
  | const c => simp [linear, column]
  | param i =>
    simp only [linear, column, ContinuousLinearMap.proj_apply]
    by_cases h : k = i
    · subst i; simp
    · simp [Pi.single_eq_of_ne (Ne.symm h), h]
  | integral s => rfl
  | add a b ha hb => simpa only [linear, column, ContinuousLinearMap.add_apply] using congrArg₂ (·+·) ha hb
  | mul a b ha hb => simp only [linear, column, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ha, hb]
  | neg a ha => simpa only [linear, column, ContinuousLinearMap.neg_apply] using congrArg Neg.neg ha

end Expr

#print axioms Expr.hasFDerivAt_value
#print axioms Expr.linear_single

end CatalanCore.Uniform.Decay.Machine.SolveAux


