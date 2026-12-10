module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Embedding
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Block
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Diagonal

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

set_option maxHeartbeats 800000 in
theorem core_diagonal_normalization (G : Mat2) (a d v e e₁ e₃ O₀ O₁ O₂ O₃ ell x y A B S r : ℂ)
    (ha : a ≠ 0) (hO₀ : O₀ ≠ 0) (hO₁ : O₁ ≠ 0) (hO₂ : O₂ ≠ 0) (hO₃ : O₃ ≠ 0)
    (hA : e * a / O₀ = x * A) (hB : e * d / O₂ = y * B)
    (hR : d * r / a = ell) (hS : e₁ * v / O₁ = S) (h3 : e₃ / O₃ = 1) :
    Matrix.diagonal (![e, e₁, e, e₃] : Fin 4 → ℂ) *
        embed02 (G * Matrix.diagonal (![a, d] : Fin 2 → ℂ)) *
        Matrix.diagonal (![1, v, 1, 1] : Fin 4 → ℂ) *
        (1 + Matrix.single 2 0 r) * (Matrix.diagonal (![O₀, O₁, O₂, O₃] : Fin 4 → ℂ))⁻¹ =
      embed02 (G * !![1, 0; ell, 1] * Matrix.diagonal (![x, y] : Fin 2 → ℂ)) *
        Matrix.diagonal (![A, S, B, 1] : Fin 4 → ℂ) := by
  have hdr : d * r = ell * a := (div_eq_iff ha).mp hR
  have hR' : e * d * r / O₀ = ell * (x * A) := by
    calc
      _ = e * (d * r) / O₀ := by ring
      _ = e * (ell * a) / O₀ := by rw [hdr]
      _ = ell * (e * a / O₀) := by ring
      _ = _ := by rw [hA]
  have hO : ∀ i : Fin 4, (![O₀, O₁, O₂, O₃] : Fin 4 → ℂ) i ≠ 0 := by
    intro i
    fin_cases i <;> assumption
  rw [StepsProof.diagonal_inv _ hO]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed02, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply,
      Matrix.single_apply, Matrix.one_apply]
  all_goals field_simp [hO₀, hO₁, hO₂, hO₃] at hA hB hR' hS h3 ⊢
  all_goals first
    | assumption
    | linear_combination (G 0 0) * hA + (G 0 1) * hR'
    | linear_combination (G 1 0) * hA + (G 1 1) * hR'
    | linear_combination (G 0 1) * hB
    | linear_combination (G 1 1) * hB
    | linear_combination hS
    | linear_combination h3

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
