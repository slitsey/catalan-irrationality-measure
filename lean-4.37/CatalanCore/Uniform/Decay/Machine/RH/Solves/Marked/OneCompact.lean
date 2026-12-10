module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneModelUniform

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem one_base_compact_bounds {K : Set ℂ} (hK : IsCompact K)
    (havoid : ∀ z ∈ K, z ≠ 1 ∧ z ≠ -1) :
    ∃ S > (0 : ℝ), ∀ z ∈ K, ‖oneBase (Beta.sq z)‖ ≤ S ∧ ‖(oneBase (Beta.sq z))⁻¹‖ ≤ S := by
  have hn : Continuous (fun z : ℂ => ‖Beta.sq z‖) := by
    have he : (fun z : ℂ => ‖Beta.sq z‖) = fun z => Real.sqrt ‖z ^ 2 - 1‖ := funext Beta.norm_sq_eq_sqrt
    rw [he]
    fun_prop
  have hne : ∀ z ∈ K, 2 * ‖Beta.sq z‖ ≠ (0 : ℝ) := by
    intro z hz
    exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr (Weights.sq_ne_zero (havoid z hz).1 (havoid z hz).2))
  have hi : ContinuousOn (fun z : ℂ => ‖(2 * Beta.sq z)⁻¹‖) K := by
    have hh := ((continuous_const.mul hn).continuousOn.inv₀ hne)
    convert hh using 1
    funext z
    simp only [norm_inv, norm_mul, Complex.norm_ofNat]
    rfl
  let W : ℂ → ℝ := fun z => max (max 1 ‖Beta.sq z‖) (max 1 ‖(2 * Beta.sq z)⁻¹‖)
  have hW : ContinuousOn W K := by
    intro z hz
    exact (continuousWithinAt_const.max (hn.continuousAt.continuousWithinAt)).max
      (continuousWithinAt_const.max (hi z hz))
  obtain ⟨L, hL⟩ := hK.bddAbove_image hW
  let S : ℝ := 4 * (max L 1 + 1)
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨S, hS, ?_⟩
  intro z hz
  have hWz : W z ≤ L := hL (mem_image_of_mem W hz)
  have h1 : max 1 ‖Beta.sq z‖ ≤ max L 1 + 1 := by
    have hh := le_max_left (max 1 ‖Beta.sq z‖) (max 1 ‖(2 * Beta.sq z)⁻¹‖)
    dsimp [W] at hWz
    linarith [le_max_left L 1]
  have h2 : max 1 ‖(2 * Beta.sq z)⁻¹‖ ≤ max L 1 + 1 := by
    have hh := le_max_right (max 1 ‖Beta.sq z‖) (max 1 ‖(2 * Beta.sq z)⁻¹‖)
    dsimp [W] at hWz
    linarith [le_max_left L 1]
  constructor
  · exact (oneBase_norm_le _).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  · rw [oneBase_inverse (Weights.sq_ne_zero (havoid z hz).1 (havoid z hz).2)]
    exact (oneBaseInverse_norm_le _).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

theorem oneModel_bounds_of_base {κ : ℂ} (hκ : ‖κ‖ = 1) (z : ℂ) {S : ℝ} (hS : 0 < S)
    (hbase : ‖oneBase (Beta.sq z)‖ ≤ S ∧ ‖(oneBase (Beta.sq z))⁻¹‖ ≤ S) :
    ‖oneModel κ z‖ ≤ S ∧ ‖(oneModel κ z)⁻¹‖ ≤ S := by
  have he (b : Bool) (a : Fin 4) :
      ‖(if b then (![κ⁻¹, κ, 1, 1] : Fin 4 → ℂ) else ![κ, κ, κ⁻¹ ^ 2, 1]) a‖ = 1 := by
    cases b <;> fin_cases a <;> simp [hκ]
  have hd (b : Bool) : ‖oneDiagonal b κ‖ ≤ 1 ∧ ‖(oneDiagonal b κ)⁻¹‖ ≤ 1 :=
    ⟨diagonal_norm_le_one_of_unit _ (he b), diagonal_inverse_norm_le_one_of_unit _ (he b)⟩
  have hc (b : Bool) : ‖oneBase (Beta.sq z) * oneDiagonal b κ‖ ≤ S ∧
      ‖(oneBase (Beta.sq z) * oneDiagonal b κ)⁻¹‖ ≤ S := by
    constructor
    · exact (norm_mul_le _ _).trans ((mul_le_mul hbase.1 (hd b).1 (norm_nonneg _) hS.le).trans (by simp))
    · rw [Matrix.mul_inv_rev]
      exact (norm_mul_le _ _).trans ((mul_le_mul (hd b).2 hbase.2 (norm_nonneg _) zero_le_one).trans (by simp))
  unfold oneModel
  split_ifs
  · simpa only [oneUpper, oneDiagonal, ite_true] using hc true
  · simpa only [oneLower, oneDiagonal, Bool.false_eq_true, ite_false] using hc false

theorem oneModel_compact_bounded {K : Set ℂ} (hK : IsCompact K)
    (havoid : ∀ z ∈ K, z ≠ 1 ∧ z ≠ -1) :
    ∃ S > (0 : ℝ), ∀ κ : ℂ, ‖κ‖ = 1 → ∀ z ∈ K,
      ‖oneModel κ z‖ ≤ S ∧ ‖(oneModel κ z)⁻¹‖ ≤ S := by
  obtain ⟨S, hS, hb⟩ := one_base_compact_bounds hK havoid
  exact ⟨S, hS, fun κ hκ z hz => oneModel_bounds_of_base hκ z hS (hb z hz)⟩

theorem oneModel_compact_continuity {K : Set ℂ} (hK : IsCompact K)
    (havoid : ∀ z ∈ K, z ≠ 1 ∧ z ≠ -1) {κ : ℂ} (hκ : κ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ' in 𝓝 κ, ∀ z ∈ K,
      ‖oneModel κ' z - oneModel κ z‖ ≤ ε ∧ ‖(oneModel κ' z)⁻¹ - (oneModel κ z)⁻¹‖ ≤ ε := by
  obtain ⟨S, hS, hb⟩ := one_base_compact_bounds hK havoid
  exact oneModel_uniform_continuity_of_base hS hb hκ hε

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
