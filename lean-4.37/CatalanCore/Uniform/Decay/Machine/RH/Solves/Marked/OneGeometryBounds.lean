module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneEndpoint

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

theorem one_disc_geometry {z : ℂ} (hz : ‖z - 1‖ ≤ (1 / 4 : ℝ)) :
    (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ 1 ≤ ‖z + 1‖ ∧ ‖z ^ 2 - 1‖ ≤ 1 ∧
      ‖Beta.sq z‖ ≤ 1 ∧ ‖Beta.cutSq z‖ ≤ 1 := by
  have hr : 0 ≤ ‖z - 1‖ := norm_nonneg _
  have hnz : ‖z‖ ≤ ‖z - 1‖ + 1 := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le (z - 1) (1 : ℂ)
  have h1 : (1 : ℝ) ≤ ‖z‖ + ‖z - 1‖ := by
    have hh := norm_sub_le z (z - 1)
    rw [show z - (z - 1) = 1 by ring, norm_one] at hh
    exact hh
  have hzp : ‖z + 1‖ ≤ ‖z - 1‖ + 2 := by
    have hh := norm_add_le (z - 1) (2 : ℂ)
    rw [show z - 1 + 2 = z + 1 by ring] at hh
    norm_num at hh
    exact hh
  have h2 : (2 : ℝ) ≤ ‖z + 1‖ + ‖z - 1‖ := by
    have hh := norm_sub_le (z + 1) (z - 1)
    rw [show z + 1 - (z - 1) = 2 by ring] at hh
    norm_num at hh
    exact hh
  have hp : ‖z ^ 2 - 1‖ = ‖z - 1‖ * ‖z + 1‖ := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, norm_mul]
  have hprod : ‖z ^ 2 - 1‖ ≤ 1 := by
    rw [hp]
    have hzp3 : ‖z + 1‖ ≤ 3 := by linarith
    have hh := mul_le_mul hz hzp3 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith
  have hs := congrArg norm (Beta.sq_squared z)
  have hc := congrArg norm (Beta.cutSq_squared z)
  rw [norm_pow] at hs hc
  refine ⟨by linarith, by linarith, by linarith, hprod, ?_, ?_⟩
  · nlinarith [norm_nonneg (Beta.sq z)]
  · nlinarith [norm_nonneg (Beta.cutSq z)]

noncomputable def oneInverseFactor (z : ℂ) : ℝ := max 1 ‖(2 * Beta.sq z)⁻¹‖

theorem one_inverse_factor_bounds {z : ℂ} (hz : ‖z - 1‖ ≤ (1 / 4 : ℝ)) (him : z.im ≠ 0) :
    ‖z - 1‖ * oneInverseFactor z ≤ 1 ∧ ‖z - 1‖ * oneInverseFactor z ^ 2 ≤ 1 := by
  let r : ℝ := ‖z - 1‖
  let I : ℝ := ‖(2 * Beta.sq z)⁻¹‖
  have hr : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hn : ‖Beta.sq z‖ ≠ 0 := norm_ne_zero_iff.mpr (Beta.sq_ne_zero_offReal him)
  have hi : I ^ 2 * (4 * ‖Beta.sq z‖ ^ 2) = 1 := by
    dsimp [I]
    simp only [norm_inv, norm_mul]
    norm_num <;> field_simp [hn] <;> ring
  rw [Beta.norm_sq_product] at hi
  have hzP := (one_disc_geometry hz).2.2.1
  have hbase : r * I ^ 2 ≤ 1 := by
    have he : r * I ^ 2 * ‖z + 1‖ = (1 / 4 : ℝ) := by dsimp [r]; nlinarith [hi]
    calc
      _ ≤ r * I ^ 2 * ‖z + 1‖ := le_mul_of_one_le_right (mul_nonneg hr (sq_nonneg I)) hzP
      _ = 1 / 4 := he
      _ ≤ 1 := by norm_num
  change r * max 1 I ≤ 1 ∧ r * max 1 I ^ 2 ≤ 1
  rcases le_total I 1 with hI | hI
  · rw [max_eq_left hI]
    simpa using And.intro hr1 hr1
  · rw [max_eq_right hI]
    refine ⟨?_, hbase⟩
    have hi2 : I ≤ I ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hi2 hr).trans hbase

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
