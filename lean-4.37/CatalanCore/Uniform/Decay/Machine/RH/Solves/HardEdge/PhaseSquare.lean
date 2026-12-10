module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Identify

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set

/-- Squaring removes the hard-edge branch completely. -/
theorem localPhase_sq (b : ℂ → ℂ) (e z : ℂ) :
    localPhase b e z ^ 2 = (z - e) * primitiveCoefficient b e z ^ 2 := by
  rw [localPhase, mul_pow, ← Complex.cpow_mul_nat]
  norm_num

/-- The analytic hard-edge coordinate is the square of the phase divided by sixteen. -/
theorem phase_square_coordinate {b : ℂ → ℂ} {e : ℂ}
    (hb : AnalyticAt ℂ b e) (hb0 : b e ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      ∀ z, 16 * f z = localPhase b e z ^ 2 := by
  obtain ⟨f, hf, hf0, hdf, he⟩ := analytic_square_coordinate
    (primitiveCoefficient_analyticAt hb) (primitiveCoefficient_ne hb0)
  refine ⟨f, hf, hf0, hdf, ?_⟩
  intro z
  rw [localPhase_sq]
  exact he z

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
