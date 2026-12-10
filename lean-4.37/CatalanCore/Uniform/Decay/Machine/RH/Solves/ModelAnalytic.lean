module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.MatrixLimit
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves
open Filter Topology Set Matrix Metric
open scoped Matrix.Norms.Operator

/-- Assemble entrywise analyticity in the matrix operator norm, avoiding the Pi norm mismatch. -/
theorem analyticAt_matrix_of_entries {G : ℂ → Mat} {x : ℂ}
    (h : ∀ r a, AnalyticAt ℂ (fun z => G z r a) x) : AnalyticAt ℂ G x := by
  have heq : G = fun z => ∑ r : Fin 4, ∑ a : Fin 4, (G z r a) • (Matrix.single r a 1 : Mat) := by
    funext z
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single (G z)
  rw [heq]
  apply Finset.analyticAt_fun_sum
  intro r _
  apply Finset.analyticAt_fun_sum
  intro a _
  exact (h r a).smul analyticAt_const

theorem analyticAt_matrix_inv {G : ℂ → Mat} {x : ℂ}
    (hG : AnalyticAt ℂ G x) (hunit : IsUnit (G x)) :
    AnalyticAt ℂ (fun z => (G z)⁻¹) x := by
  obtain ⟨u, hu⟩ := hunit
  have hinv : AnalyticAt ℂ Ring.inverse (G x) := by
    rw [← hu]
    exact analyticAt_inverse (𝕜 := ℂ) u
  simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using hinv.comp hG

end CatalanCore.Uniform.Decay.Machine.RH.Solves

