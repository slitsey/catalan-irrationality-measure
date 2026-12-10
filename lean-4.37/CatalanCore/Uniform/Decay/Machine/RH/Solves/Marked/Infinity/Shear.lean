module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Model
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Bounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Matrix Filter Topology Set
open scoped Matrix.Norms.Operator

noncomputable def shear (s t : ℂ) : Mat := 1 + single 0 2 s + single 1 2 t

theorem shear_eq_triangular (s t : ℂ) : shear s t = triangular s t 0 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, triangular, Matrix.one_apply, Matrix.single_apply]

theorem shear_inverse (s t : ℂ) : (shear s t)⁻¹ = shear (-s) (-t) := by
  simp only [shear_eq_triangular, triangular_inverse, mul_zero, sub_zero, neg_zero]

theorem shear_norms (s t : ℂ) : ‖shear s t‖ ≤ 1 + ‖s‖ + ‖t‖ ∧
    ‖(shear s t)⁻¹‖ ≤ 1 + ‖s‖ + ‖t‖ := by
  constructor
  · simpa only [shear_eq_triangular, norm_zero, add_zero] using triangular_norm_le s t 0 0 0
  · rw [shear_inverse]
    simpa only [shear_eq_triangular, norm_zero, add_zero, norm_neg] using triangular_norm_le (-s) (-t) 0 0 0

noncomputable def modelShear (v : ℤ) (z s t : ℂ) : Mat := model v z + single 0 2 s + single 1 2 t

theorem modelShear_normalized (v : ℤ) {z : ℂ} (hz : z ≠ 0) (s t : ℂ) :
    modelShear v z s t * normalizer v z = shear s t := by
  rw [modelShear, Matrix.add_mul, Matrix.add_mul, model_mul_normalizer v hz]
  have h0 : single 0 2 s * normalizer v z = single 0 2 s := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normalizer, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.diagonal_apply]
  have h1 : single 1 2 t * normalizer v z = single 1 2 t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normalizer, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.diagonal_apply]
  rw [h0, h1]
  rfl

theorem modelShear_inverse (v : ℤ) {z : ℂ} (hz : z ≠ 0) (s t : ℂ) :
    (modelShear v z s t)⁻¹ = normalizer v z + single 0 2 (-(z ^ (-v) * s)) + single 1 2 (-(z⁻¹ * t)) := by
  apply Matrix.inv_eq_right_inv
  have hpow : z ^ v * z ^ (-v) = 1 := by rw [_root_.zpow_neg, mul_inv_cancel₀ (zpow_ne_zero v hz)]
  have hpow' : z ^ (-v) * z ^ v = 1 := by rw [mul_comm]; exact hpow
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [modelShear, model, normalizer, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply, hz, hpow, hpow', _root_.zpow_neg]
  all_goals field_simp [hz] <;> ring

theorem modelShear_errors (v : ℤ) {z : ℂ} (hz : z ≠ 0) (s t : ℂ) :
    ‖modelShear v z s t - model v z‖ ≤ 4 * (‖s‖ + ‖t‖) ∧
    ‖(modelShear v z s t)⁻¹ - (model v z)⁻¹‖ ≤
      4 * (‖z ^ (-v)‖ * ‖s‖ + ‖z⁻¹‖ * ‖t‖) := by
  constructor
  · have he : modelShear v z s t - model v z = single 0 2 s + single 1 2 t := by unfold modelShear; abel
    rw [he]
    exact (norm_add_le _ _).trans (by
      have h0 := Seams.norm_single_le 0 2 s
      have h1 := Seams.norm_single_le 1 2 t
      linarith)
  · rw [modelShear_inverse v hz, model_inverse v hz]
    have he : normalizer v z + single 0 2 (-(z ^ (-v) * s)) + single 1 2 (-(z⁻¹ * t)) - normalizer v z =
        single 0 2 (-(z ^ (-v) * s)) + single 1 2 (-(z⁻¹ * t)) := by abel
    rw [he]
    apply (norm_add_le _ _).trans
    have h0 := Seams.norm_single_le 0 2 (-(z ^ (-v) * s))
    have h1 := Seams.norm_single_le 1 2 (-(z⁻¹ * t))
    simp only [norm_neg, norm_mul] at h0 h1
    linarith

#print axioms modelShear_normalized
#print axioms modelShear_inverse
#print axioms modelShear_errors

theorem inverse_power_norm_le_one (n : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖z ^ (-(n : ℤ))‖ ≤ 1 ∧ ‖z⁻¹‖ ≤ 1 := by
  constructor
  · rw [_root_.zpow_neg, zpow_natCast, norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz

theorem modelShear_uniform_errors (n : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) (s t : ℂ) :
    ‖modelShear (n : ℤ) z s t - model (n : ℤ) z‖ ≤ 4 * (‖s‖ + ‖t‖) ∧
    ‖(modelShear (n : ℤ) z s t)⁻¹ - (model (n : ℤ) z)⁻¹‖ ≤ 4 * (‖s‖ + ‖t‖) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
  have he := modelShear_errors (n : ℤ) hz0 s t
  obtain ⟨h0, h1⟩ := inverse_power_norm_le_one n hz
  refine ⟨he.1, he.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add (by simpa using mul_le_mul_of_nonneg_right h0 (norm_nonneg s))
      (by simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg t))) (by norm_num)

#print axioms modelShear_uniform_errors

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
