module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.DensityRelation

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

noncomputable def positiveWeight (t k : ℂ) : Fin 2 → ℂ := ![-t / 4, -(t * k) / 4]

noncomputable def exteriorWeight (t k : ℂ) (x : ℝ) (a : Fin 2) : ℂ :=
  if x < 0 then -1 / 2 else positiveWeight t k a

noncomputable def exteriorJump (p : Beta.Tuple) (t k : ℂ) (x : ℝ) (z : ℂ) (a : Fin 2) : ℂ :=
  2 * Real.pi * I * exteriorWeight t k x a * rowKernel p (rowExponent p a) z

theorem positiveWeight_norm {t k : ℂ} (ht : ‖t‖ = 1) (hk : ‖k‖ ≤ 1) (a : Fin 2) :
    ‖positiveWeight t k a‖ ≤ 1 := by
  fin_cases a <;> simp [positiveWeight, norm_div, norm_neg, norm_mul, ht]
  <;> linarith

theorem z₁_negative_power (z : ℂ) (g : ℤ) : Beta.z₁ z ^ (-g) = Beta.z₂ z ^ g := by
  rw [← _root_.inv_zpow', inv_eq_of_mul_eq_one_right (Beta.z₁_mul_z₂ z)]

theorem exterior_jump_eq (p : Beta.Tuple) (t k : ℂ) {x : ℝ} (hx : x < -1 ∨ 1 < x) (z : ℂ) :
    Beta.jump p t k x z = shear (exteriorJump p t k x z 0) (exteriorJump p t k x z 1) := by
  have hp : (Beta.z₁ z ^ p.g)⁻¹ = Beta.z₂ z ^ p.g := by
    rw [← _root_.inv_zpow, inv_eq_of_mul_eq_one_right (Beta.z₁_mul_z₂ z)]
  rcases hx with hx | hx
  · have hx0 : x < 0 := by linarith
    ext i a
    fin_cases i <;> fin_cases a <;>
      simp [Beta.jump, hx, exteriorJump, exteriorWeight, hx0, rowKernel, rowExponent,
        shear, Matrix.single_apply, Matrix.one_apply, hp]
      <;> ring
  · have hn1 : ¬x < -1 := by linarith
    have hn0 : ¬x < 0 := by linarith
    have hn : ¬x < 1 := by linarith
    ext i a
    fin_cases i <;> fin_cases a <;>
      simp [Beta.jump, hn1, hn0, hn, exteriorJump, exteriorWeight, positiveWeight,
        rowKernel, rowExponent, shear, Matrix.single_apply, Matrix.one_apply, hp]
      <;> ring

#print axioms exterior_jump_eq

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
