module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open scoped BigOperators

/-- A real linear map is the sum of its coordinate columns. -/
theorem linear_apply_columns {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (Fin n → ℝ) →L[ℝ] E) (v : Fin n → ℝ) :
    L v = ∑ k, v k • L (Pi.single k 1) := by
  have he : (∑ k, v k • (Pi.single k 1 : Fin n → ℝ)) = v := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
  calc
    L v = L (∑ k, v k • (Pi.single k 1 : Fin n → ℝ)) := congrArg L he.symm
    _ = _ := by simp only [map_sum,map_smul]

/-- In the sup norm, the sum of column bounds dominates the operator norm. -/
theorem opNorm_le_column_sum {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (Fin n → ℝ) →L[ℝ] E) {b : Fin n → ℝ}
    (hb : ∀ k, ‖L (Pi.single k 1)‖ ≤ b k) : ‖L‖ ≤ ∑ k, b k := by
  have hb0 : ∀ k, 0 ≤ b k := fun k => (norm_nonneg _).trans (hb k)
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun k _ => hb0 k))
  intro v
  rw [linear_apply_columns]
  calc
    ‖∑ k, v k • L (Pi.single k 1)‖ ≤ ∑ k, ‖v k • L (Pi.single k 1)‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖v‖ * b k := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm v k) (hb k) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ k, b k) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

#print axioms opNorm_le_column_sum

end CatalanCore.Uniform.Decay.Machine.SolveAux
