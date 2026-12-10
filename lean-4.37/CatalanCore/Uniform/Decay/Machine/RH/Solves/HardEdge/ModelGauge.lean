module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelHolomorphic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix
open scoped Matrix.Norms.Operator

noncomputable def modelGauge (sign κ : ℂ) (upper : Bool) : Mat :=
  Matrix.diagonal (![(if upper then κ⁻¹ else κ), κ, sign * (if upper then κ else κ⁻¹), 1] : Fin 4 → ℂ)

theorem modelFrame_factor (p : Beta.Tuple) (sign κ : ℂ) (upper : Bool) {w : ℂ}
    (hw : w ≠ 0) (d q s : ℂ) :
    modelFrame p sign κ upper w d q s =
      modelFrame p 1 1 true w d q s * modelGauge sign κ upper := by
  rw [modelFrame_formula p sign κ upper hw, modelFrame_formula p 1 1 true hw]
  cases upper <;> ext r a
  all_goals fin_cases r <;> fin_cases a <;>
    simp [modelCore, modelGauge, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;> ring

theorem modelGauge_inverse {sign κ : ℂ} (hsign : sign ≠ 0) (hκ : κ ≠ 0) (upper : Bool) :
    (modelGauge sign κ upper)⁻¹ = modelGauge sign⁻¹ κ⁻¹ upper := by
  apply Matrix.inv_eq_right_inv
  cases upper <;> ext r a
  all_goals fin_cases r <;> fin_cases a <;>
    simp [modelGauge, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply,
      Matrix.one_apply, hsign, hκ, _root_.mul_inv_rev] <;> field_simp <;> ring

theorem modelGauge_norm_le {sign κ : ℂ} (hsign : ‖sign‖ = 1) (hκ : ‖κ‖ = 1) (upper : Bool) :
    ‖modelGauge sign κ upper‖ ≤ 1 := by
  rw [modelGauge, Matrix.linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro a
  cases upper <;> fin_cases a <;> simp [norm_mul, norm_inv, hsign, hκ]

theorem modelGauge_inverse_norm_le {sign κ : ℂ} (hsign : ‖sign‖ = 1) (hκ : ‖κ‖ = 1) (upper : Bool) :
    ‖(modelGauge sign κ upper)⁻¹‖ ≤ 1 := by
  have hs : sign ≠ 0 := by intro he; simp [he] at hsign
  have hk : κ ≠ 0 := by intro he; simp [he] at hκ
  rw [modelGauge_inverse hs hk]
  exact modelGauge_norm_le (by simp [norm_inv, hsign]) (by simp [norm_inv, hκ]) upper

theorem modelGauge_analyticAt (sign : ℂ) (upper : Bool) {κ : ℂ} (hκ : κ ≠ 0) :
    AnalyticAt ℂ (fun a => modelGauge sign a upper) κ := by
  apply analyticAt_matrix_of_entries
  intro r a
  cases upper <;> fin_cases r <;> fin_cases a <;> simp only [modelGauge, Matrix.diagonal]
  all_goals norm_num
  all_goals fun_prop (disch := exact hκ)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
