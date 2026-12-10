module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Matrix Bornology
open scoped Matrix.Norms.Operator

noncomputable def model (v : ℤ) (z : ℂ) : Mat := Matrix.diagonal ![z ^ v, z, 1, z ^ (-v)]

noncomputable def normalizer (v : ℤ) (z : ℂ) : Mat := Matrix.diagonal ![z ^ (-v), z⁻¹, 1, z ^ v]

theorem model_mul_normalizer (v : ℤ) {z : ℂ} (hz : z ≠ 0) : model v z * normalizer v z = 1 := by
  rw [model, normalizer, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext a
  fin_cases a <;> simp [_root_.zpow_neg, hz, zpow_ne_zero _ hz]

theorem normalizer_mul_model (v : ℤ) {z : ℂ} (hz : z ≠ 0) : normalizer v z * model v z = 1 := by
  rw [normalizer, model, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext a
  fin_cases a <;> simp [_root_.zpow_neg, hz, zpow_ne_zero _ hz]

theorem model_inverse (v : ℤ) {z : ℂ} (hz : z ≠ 0) : (model v z)⁻¹ = normalizer v z :=
  Matrix.inv_eq_left_inv (normalizer_mul_model v hz)

theorem model_unit (v : ℤ) {z : ℂ} (hz : z ≠ 0) : IsUnit (model v z) := by
  rw [model, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro a
  fin_cases a <;> simp [hz, zpow_ne_zero _ hz]

theorem model_analytic (v : ℤ) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (model v) z := by
  apply analyticAt_matrix_of_entries
  intro r a
  by_cases hra : r = a
  · subst a
    simp only [model, Matrix.diagonal_apply_eq]
    fin_cases r
    · exact analyticAt_id.zpow hz
    · exact analyticAt_id
    · exact analyticAt_const
    · exact analyticAt_id.zpow hz
  · simp only [model, Matrix.diagonal_apply_ne _ hra]
    exact analyticAt_const

theorem normalizer_analytic (v : ℤ) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (normalizer v) z := by
  apply analyticAt_matrix_of_entries
  intro r a
  by_cases hra : r = a
  · subst a
    simp only [normalizer, Matrix.diagonal_apply_eq]
    fin_cases r
    · exact analyticAt_id.zpow hz
    · exact analyticAt_id.inv hz
    · exact analyticAt_const
    · exact analyticAt_id.zpow hz
  · simp only [normalizer, Matrix.diagonal_apply_ne _ hra]
    exact analyticAt_const

theorem model_limit (v : ℤ) :
    Tendsto (fun z : ℂ => model v z * normalizer v z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  exact (model_mul_normalizer v (by intro he; apply hz; simp [he])).symm

#print axioms model_limit
#print axioms model_analytic
#print axioms model_unit

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
