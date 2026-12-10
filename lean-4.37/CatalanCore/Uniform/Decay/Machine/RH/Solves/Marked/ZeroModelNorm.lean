module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroModel

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem zeroLower_norm {κ : ℂ} (hκ : ‖κ‖ = 1) : ‖zeroLower κ‖ = 1 := by
  have hκN : ‖κ‖₊ = 1 := by
    apply NNReal.coe_injective
    simpa only [coe_nnNorm, NNReal.coe_one] using hκ
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, ‖zeroLower κ i j‖₊ = 1 := by
    intro i
    fin_cases i <;> simp [zeroLower, Fin.sum_univ_succ, hκN]
  rw [Matrix.linfty_opNorm_def]
  simp only [hrow, Finset.sup_const Finset.univ_nonempty, NNReal.coe_one]

theorem zeroLowerInverse_norm {κ : ℂ} (hκ : ‖κ‖ = 1) : ‖zeroLowerInverse κ‖ = 1 := by
  have hκN : ‖κ‖₊ = 1 := by
    apply NNReal.coe_injective
    simpa only [coe_nnNorm, NNReal.coe_one] using hκ
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, ‖zeroLowerInverse κ i j‖₊ = 1 := by
    intro i
    fin_cases i <;> simp [zeroLowerInverse, Fin.sum_univ_succ, hκN]
  rw [Matrix.linfty_opNorm_def]
  simp only [hrow, Finset.sup_const Finset.univ_nonempty, NNReal.coe_one]

theorem zeroLower_inverse {κ : ℂ} (hκ : κ ≠ 0) : (zeroLower κ)⁻¹ = zeroLowerInverse κ :=
  Matrix.inv_eq_right_inv (zeroLower_mul_inverse hκ).1

theorem zeroModel_norms {κ : ℂ} (hκ : ‖κ‖ = 1) (z : ℂ) :
    ‖zeroModel κ z‖ = 1 ∧ ‖(zeroModel κ z)⁻¹‖ = 1 := by
  have hk := Weights.ne_zero_of_norm_eq_one hκ
  unfold zeroModel
  split_ifs
  · simp
  · exact ⟨zeroLower_norm hκ, by rw [zeroLower_inverse hk]; exact zeroLowerInverse_norm hκ⟩

theorem zeroLower_analytic {κ : ℂ} (hκ : κ ≠ 0) : AnalyticAt ℂ zeroLower κ := by
  unfold zeroLower
  apply analyticAt_matrix_of_entries
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;>
    first | exact analyticAt_id.pow 2 | exact (analyticAt_id.inv hκ).pow 2 | exact analyticAt_const

theorem zeroLowerInverse_analytic {κ : ℂ} (hκ : κ ≠ 0) : AnalyticAt ℂ zeroLowerInverse κ := by
  unfold zeroLowerInverse
  apply analyticAt_matrix_of_entries
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;>
    first | exact analyticAt_id.pow 2 | exact (analyticAt_id.inv hκ).pow 2 | exact analyticAt_const

/-- Parameter continuity is uniform in the whole zero disc and both half planes. -/
theorem zeroModel_uniform_continuity {κ : ℂ} (hκ : κ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ' in 𝓝 κ, κ' ≠ 0 → ∀ z : ℂ,
      ‖zeroModel κ' z - zeroModel κ z‖ ≤ ε ∧
      ‖(zeroModel κ' z)⁻¹ - (zeroModel κ z)⁻¹‖ ≤ ε := by
  have hL : ∀ᶠ κ' in 𝓝 κ, ‖zeroLower κ' - zeroLower κ‖ < ε := by
    have ht : Tendsto (fun κ' => ‖zeroLower κ' - zeroLower κ‖) (𝓝 κ) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        ((zeroLower_analytic hκ).continuousAt.tendsto.sub_const (zeroLower κ)).norm
    exact ht.eventually (Iio_mem_nhds hε)
  have hI : ∀ᶠ κ' in 𝓝 κ, ‖zeroLowerInverse κ' - zeroLowerInverse κ‖ < ε := by
    have ht : Tendsto (fun κ' => ‖zeroLowerInverse κ' - zeroLowerInverse κ‖) (𝓝 κ) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        ((zeroLowerInverse_analytic hκ).continuousAt.tendsto.sub_const (zeroLowerInverse κ)).norm
    exact ht.eventually (Iio_mem_nhds hε)
  filter_upwards [hL, hI] with κ' hκL hκI hκ' z
  unfold zeroModel
  split_ifs
  · simp [hε.le]
  · rw [zeroLower_inverse hκ', zeroLower_inverse hκ]
    exact ⟨hκL.le, hκI.le⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
