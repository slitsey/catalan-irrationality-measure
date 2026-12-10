module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneNorm

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

noncomputable def oneDiagonal (upper : Bool) (κ : ℂ) : Mat :=
  diagonal (if upper then (![κ⁻¹, κ, 1, 1] : Fin 4 → ℂ) else ![κ, κ, κ⁻¹ ^ 2, 1])

theorem oneDiagonal_unit (b : Bool) {κ : ℂ} (hκ : κ ≠ 0) : IsUnit (oneDiagonal b κ) := by
  cases b <;> unfold oneDiagonal <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff] <;> intro a <;> fin_cases a <;> simp [hκ]

theorem oneDiagonal_analytic (b : Bool) {κ : ℂ} (hκ : κ ≠ 0) : AnalyticAt ℂ (oneDiagonal b) κ := by
  cases b <;> unfold oneDiagonal <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals
    apply analyticAt_matrix_of_entries
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
        first | exact analyticAt_id | exact analyticAt_const | exact analyticAt_id.inv hκ | exact (analyticAt_id.inv hκ).pow 2
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact analyticAt_const

/-- Parameter continuity of the branch model is uniform whenever the branch frame and inverse are bounded. -/
theorem oneModel_uniform_continuity_of_base {K : Set ℂ} {S : ℝ} (hS : 0 < S)
    (hbase : ∀ z ∈ K, ‖oneBase (Beta.sq z)‖ ≤ S ∧ ‖(oneBase (Beta.sq z))⁻¹‖ ≤ S)
    {κ : ℂ} (hκ : κ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ' in 𝓝 κ, ∀ z ∈ K,
      ‖oneModel κ' z - oneModel κ z‖ ≤ ε ∧
      ‖(oneModel κ' z)⁻¹ - (oneModel κ z)⁻¹‖ ≤ ε := by
  have hsmall (b : Bool) : ∀ᶠ κ' in 𝓝 κ,
      ‖oneDiagonal b κ' - oneDiagonal b κ‖ ≤ ε / S ∧
      ‖(oneDiagonal b κ')⁻¹ - (oneDiagonal b κ)⁻¹‖ ≤ ε / S := by
    have hd := (oneDiagonal_analytic b hκ).continuousAt.tendsto
    have hi := (analyticAt_matrix_inv (oneDiagonal_analytic b hκ) (oneDiagonal_unit b hκ)).continuousAt.tendsto
    have hd' : Tendsto (fun κ' => ‖oneDiagonal b κ' - oneDiagonal b κ‖) (𝓝 κ) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hd.sub_const (oneDiagonal b κ)).norm
    have hi' : Tendsto (fun κ' => ‖(oneDiagonal b κ')⁻¹ - (oneDiagonal b κ)⁻¹‖) (𝓝 κ) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hi.sub_const (oneDiagonal b κ)⁻¹).norm
    filter_upwards [hd'.eventually (Iio_mem_nhds (div_pos hε hS)), hi'.eventually (Iio_mem_nhds (div_pos hε hS))]
      with κ' hdκ hiκ
    exact ⟨hdκ.le, hiκ.le⟩
  filter_upwards [hsmall true, hsmall false] with κ' hU hL z hz
  have hc (b : Bool) (hb : ‖oneDiagonal b κ' - oneDiagonal b κ‖ ≤ ε / S ∧
      ‖(oneDiagonal b κ')⁻¹ - (oneDiagonal b κ)⁻¹‖ ≤ ε / S) :
      ‖oneBase (Beta.sq z) * oneDiagonal b κ' - oneBase (Beta.sq z) * oneDiagonal b κ‖ ≤ ε ∧
      ‖(oneBase (Beta.sq z) * oneDiagonal b κ')⁻¹ - (oneBase (Beta.sq z) * oneDiagonal b κ)⁻¹‖ ≤ ε := by
    constructor
    · rw [← Matrix.mul_sub]
      exact (norm_mul_le _ _).trans ((mul_le_mul (hbase z hz).1 hb.1 (norm_nonneg _) hS.le).trans (by rw [mul_div_cancel₀ ε hS.ne']))
    · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.sub_mul]
      exact (norm_mul_le _ _).trans ((mul_le_mul hb.2 (hbase z hz).2 (norm_nonneg _) (div_nonneg hε.le hS.le)).trans (by rw [div_mul_cancel₀ ε hS.ne']))
  unfold oneModel
  split_ifs
  · simpa only [oneUpper, oneDiagonal, ite_true] using hc true hU
  · simpa only [oneLower, oneDiagonal, Bool.false_eq_true, ite_false] using hc false hL

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
