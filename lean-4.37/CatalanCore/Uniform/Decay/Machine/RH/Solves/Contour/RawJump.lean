module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SeamAlgebra
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Factors
@[expose] public section
set_option autoImplicit false
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

noncomputable def freeSwap : Mat := !![0,1,0,0; 1,0,0,0; 0,0,1,0; 0,0,0,1]

theorem reciprocal_preimage (z : ℂ) : Beta.z₁ z = (Beta.z₂ z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (Beta.z₁_mul_z₂ z)

theorem preimage_ratio (g : ℤ) (z : ℂ) :
    Beta.z₂ z ^ (2*g) * Beta.z₂ z ^ (-g) = Beta.z₁ z ^ (-g) := by
  have hi : (Beta.z₂ z)⁻¹ ^ (-g) = Beta.z₂ z ^ g := by
    rw [_root_.inv_zpow,_root_.zpow_neg,_root_.inv_inv]
  rw [reciprocal_preimage,hi,← zpow_add₀ (Beta.z₂_ne_zero z)]
  congr 1
  ring

theorem raw_jump_left (p : Beta.Tuple) (t k : ℂ) {x : ℝ} (hx : x < -1) (z : ℂ) :
    Beta.jump p t k x z = (1 : Mat) + single 0 2 (rawRowWeight p t false z) +
      single 1 2 (Beta.z₂ z ^ (2*p.g) * rawRowWeight p t false z) := by
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [Beta.jump,hx,rawRowWeight,Matrix.single_apply,Matrix.one_apply,← preimage_ratio p.g z] <;> ring

theorem raw_jump_right (p : Beta.Tuple) (t k : ℂ) {x : ℝ} (hx : 1 < x) (z : ℂ) :
    Beta.jump p t k x z = (1 : Mat) + single 0 2 (rawRowWeight p t true z) +
      single 1 2 (k * Beta.z₂ z ^ (2*p.g) * rawRowWeight p t true z) := by
  have hn : ¬x < -1 := by linarith
  have h0 : ¬x < 0 := by linarith
  have h1 : ¬x < 1 := by linarith
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [Beta.jump,hn,h0,h1,rawRowWeight,Matrix.single_apply,Matrix.one_apply,← preimage_ratio p.g z] <;> ring

theorem raw_jump_negative_inner (p : Beta.Tuple) (t k : ℂ) {x : ℝ}
    (hm : -1 < x) (h0 : x < 0) (z : ℂ) : Beta.jump p t k x z = freeSwap := by
  have hn : ¬x < -1 := by linarith
  simp [Beta.jump,hn,h0,freeSwap]

theorem raw_jump_positive_inner (p : Beta.Tuple) (t k : ℂ) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < 1) (z : ℂ) :
    Beta.jump p t k x z = freeSwap + single 2 3 (columnProduct p z) := by
  have hn : ¬x < -1 := by linarith
  have hz : ¬x < 0 := by linarith
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [Beta.jump,hn,hz,h1,freeSwap,columnProduct,Matrix.single_apply]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
