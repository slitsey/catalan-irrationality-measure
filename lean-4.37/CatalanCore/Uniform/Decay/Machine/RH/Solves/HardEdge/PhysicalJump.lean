module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RawJump

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

/-- The raw left-band jump has exactly the two entries restored by decoupling. -/
theorem physical_left_jump (p : Beta.Tuple) (t k : ℂ) {x : ℝ} (hx : x < -1) (z : ℂ) :
    Beta.jump p t k x z =
      1 + Matrix.single 0 2 (rawRowWeight p t false z) +
        Matrix.single 1 2 (Beta.z₂ z ^ (2 * p.g) * rawRowWeight p t false z) := by
  have hq := Solves.z₂_ne_zero z
  have hz1 : Beta.z₁ z = (Beta.z₂ z)⁻¹ := by
    calc
      _ = Beta.z₁ z * (Beta.z₂ z * (Beta.z₂ z)⁻¹) := by rw [mul_inv_cancel₀ hq, mul_one]
      _ = _ := by rw [← mul_assoc, Solves.z₁_mul_z₂, one_mul]
  have hc : Beta.z₂ z ^ (2 * p.g) = (Beta.z₂ z ^ p.g) ^ (2 : ℕ) := by
    rw [two_mul, zpow_add₀ hq]
    ring
  have hqg : Beta.z₂ z ^ p.g ≠ 0 := zpow_ne_zero _ hq
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [Beta.jump, hx, rawRowWeight, Matrix.single_apply, Matrix.one_apply,
      hz1, _root_.inv_zpow, _root_.zpow_neg, hc] <;>
    field_simp [hqg] <;> ring

theorem physical_first_gap_jump (p : Beta.Tuple) (t k : ℂ) {x : ℝ} (hx : -1 < x ∧ x < 0) (z : ℂ) :
    Beta.jump p t k x z = (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat) := by
  simp [Beta.jump, not_lt.mpr hx.1.le, hx.2]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
