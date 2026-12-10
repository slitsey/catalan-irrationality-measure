module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RootInfinity

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Set Filter Topology Complex Bornology

private theorem sqrt_upper_parts {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (Complex.sqrt z).re ∧ 0 ≤ (Complex.sqrt z).im := by
  rw [Complex.sqrt_eq_real_add_ite, ite_eq_left hz]
  simp only [one_mul, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    mul_zero, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add]
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩

private theorem sqrt_lower_parts {z : ℂ} (hz : ¬ 0 ≤ z.im) :
    0 ≤ (Complex.sqrt z).re ∧ (Complex.sqrt z).im ≤ 0 := by
  rw [Complex.sqrt_eq_real_add_ite, ite_eq_right hz]
  simp only [neg_one_mul, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    mul_zero, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add, neg_re, neg_im, neg_zero]
  exact ⟨Real.sqrt_nonneg _, neg_nonpos.mpr (Real.sqrt_nonneg _)⟩

/-- The real shift has the same normalization from both half-planes.
This extends `LownerSheet.sqrt_ratio_tendsto` to real shifts in all directions. -/
theorem sqrt_real_shift_ratio_tendsto {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (c : ℝ) (hn : Tendsto (fun i => ‖z i‖) l atTop) :
    Tendsto (fun i => Complex.sqrt (z i - (c : ℂ)) / Complex.sqrt (z i)) l (𝓝 1) := by
  have hcz : Tendsto (fun i => (c : ℂ) / z i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div] using tendsto_const_nhds.div_atTop hn
  apply LownerSheet.tendsto_one_of_square
  · have hl : Tendsto (fun i => 1 - (c : ℂ) / z i) l (𝓝 (1 : ℂ)) := by
      simpa using tendsto_const_nhds.sub hcz
    apply hl.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    have hzi : z i ≠ 0 := norm_pos_iff.mp hi
    rw [div_pow, LownerSheet.sqrt_square, LownerSheet.sqrt_square]
    field_simp
  · apply Eventually.of_forall
    intro i
    by_cases hi : 0 ≤ (z i).im
    · obtain ⟨ha, hb⟩ := sqrt_upper_parts hi
      obtain ⟨hd, he⟩ := sqrt_upper_parts (show 0 ≤ (z i - (c : ℂ)).im by simpa)
      rw [Complex.div_re]
      exact add_nonneg (div_nonneg (mul_nonneg hd ha) (normSq_nonneg _))
        (div_nonneg (mul_nonneg he hb) (normSq_nonneg _))
    · obtain ⟨ha, hb⟩ := sqrt_lower_parts hi
      obtain ⟨hd, he⟩ := sqrt_lower_parts
        (show ¬ 0 ≤ (z i - (c : ℂ)).im by simpa only [sub_im, ofReal_im, sub_zero] using hi)
      rw [Complex.div_re]
      exact add_nonneg (div_nonneg (mul_nonneg hd ha) (normSq_nonneg _))
        (div_nonneg (mul_nonneg_of_nonpos_of_nonpos he hb) (normSq_nonneg _))

theorem tendsto_sq_ratio : Tendsto (fun z : ℂ => sq z / z) (cobounded ℂ) (𝓝 1) := by
  have hm := sqrt_real_shift_ratio_tendsto (z := fun z : ℂ => z) 1 tendsto_norm_cobounded_atTop
  have hp := sqrt_real_shift_ratio_tendsto (z := fun z : ℂ => z) (-1) tendsto_norm_cobounded_atTop
  have hh := hm.mul hp
  simp only [mul_one, Complex.ofReal_one, Complex.ofReal_neg, sub_neg_eq_add] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro z
  change Complex.sqrt (z - 1) / Complex.sqrt z *
    (Complex.sqrt (z + 1) / Complex.sqrt z) = sq z / z
  rw [div_mul_div_comm, ← pow_two, LownerSheet.sqrt_square]
  simp only [Complex.sqrt, sq, one_div]

theorem tendsto_z₂_ratio : Tendsto (fun z : ℂ => z₂ z / z) (cobounded ℂ) (𝓝 2) := by
  have hh : Tendsto (fun z : ℂ => 1 + sq z / z) (cobounded ℂ) (𝓝 2) := by
    simpa only [show (1 : ℂ) + 1 = 2 by norm_num] using
      (tendsto_const_nhds (x := (1 : ℂ))).add tendsto_sq_ratio
  apply hh.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with z hz
  have hzi : z ≠ 0 := norm_pos_iff.mp hz
  change 1 + sq z / z = (z + sq z) / z
  field_simp

theorem tendsto_z₁_mul : Tendsto (fun z : ℂ => z₁ z * z) (cobounded ℂ) (𝓝 (1 / 2 : ℂ)) := by
  have hh : Tendsto (fun z : ℂ => (z₂ z / z)⁻¹) (cobounded ℂ) (𝓝 (1 / 2 : ℂ)) := by
    simpa only [one_div] using tendsto_z₂_ratio.inv₀ (by norm_num : (2 : ℂ) ≠ 0)
  apply hh.congr'
  apply Eventually.of_forall
  intro z
  change (z₂ z / z)⁻¹ = z₁ z * z
  have hi : (z₂ z)⁻¹ = z₁ z := by
    calc
      (z₂ z)⁻¹ = (z₂ z)⁻¹ * (z₂ z * z₁ z) := by rw [mul_comm (z₂ z) (z₁ z), z₁_mul_z₂, mul_one]
      _ = z₁ z := by rw [← mul_assoc, inv_mul_cancel₀ (z₂_ne_zero z), one_mul]
  rw [inv_div, div_eq_mul_inv, hi, mul_comm]

#print axioms tendsto_sq_ratio
#print axioms tendsto_z₁_mul

end CatalanCore.Uniform.Decay.Machine.RH.Beta
