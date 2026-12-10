module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.DensityTransform

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory

theorem integrable_boundary_rational (C h : ℕ) (hC : 1 ≤ C) :
    Integrable (fun z : ℝ => (z - 1) ^ (2 * h) / (1 + z ^ 2) ^ (C + h)) := by
  have hc : Continuous (fun z : ℝ => (z - 1) ^ (2 * h) / (1 + z ^ 2) ^ (C + h)) := by
    apply Continuous.div₀ (by fun_prop) (by fun_prop)
    intro z
    exact pow_ne_zero _ (ne_of_gt (by positivity : 0 < 1 + z ^ 2))
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ h)).mono' hc.aestronglyMeasurable
  apply ae_of_all
  intro z
  have hx : 0 < 1 + z ^ 2 := by positivity
  have hx1 : 1 ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg z]
  change |(z - 1) ^ (2 * h) / (1 + z ^ 2) ^ (C + h)| ≤ _
  simp only [abs_div, abs_pow, abs_of_pos hx]
  calc
    _ ≤ ((2 : ℝ) ^ h * (1 + z ^ 2) ^ h) / (1 + z ^ 2) ^ (C + h) :=
      div_le_div_of_nonneg_right (abs_sub_one_pow_le z h) (by positivity)
    _ = (2 : ℝ) ^ h / (1 + z ^ 2) ^ C := by
      rw [pow_add]
      field_simp
    _ ≤ (2 : ℝ) ^ h / (1 + z ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hx
        (by simpa only [pow_one] using pow_le_pow_right₀ hx1 hC)
    _ = _ := by rw [div_eq_mul_inv]

theorem integrable_rowDensity_boundary {C h : ℕ} (hC : 2 ≤ C) :
    Integrable (rowDensity (1 - (C : ℤ)) C h) := by
  let g : ℝ → ℝ := fun z => (z - 1) ^ (2 * h) / (1 + z ^ 2) ^ (C + h)
  have hg : Integrable g := integrable_boundary_rational C h (by omega)
  have hm : Measurable (fun z : ℝ => z / |z|) := by fun_prop
  have hs : ∀ z : ℝ, ‖z / |z|‖ ≤ 1 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · simp only [Real.norm_eq_abs, abs_div, abs_abs, div_self (abs_ne_zero.mpr hz), le_refl]
  have hi : Integrable (fun z : ℝ => (z / |z|) * g z) := by
    apply hg.norm.mono' (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    apply ae_of_all
    intro z
    change ‖(z / |z|) * g z‖ ≤ ‖g z‖
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hs z) (norm_nonneg (g z))
  apply (hi.const_mul ((2 : ℝ) ^ C)).congr
  apply ae_of_all
  intro z
  by_cases hz : z = 0
  · subst z
    simp [rowDensity]
  · rw [rowDensity_eq_power hC hz,
      show 1 - (C : ℤ) + (C : ℤ) - 2 = -1 by ring, zpow_neg_one]
    have heq : |z| * z⁻¹ = z / |z| := by
      field_simp [hz, abs_ne_zero.mpr hz]
      nlinarith [sq_abs z]
    rw [heq]
    dsimp [g]
    ring

/-- All Laurent rows used in the four normalizations have integrable row mass. -/
theorem integrable_rowDensity_of_lower_bound {e : ℤ} {C h : ℕ} (hC : 2 ≤ C)
    (he : -1 ≤ e + (C : ℤ) - 2) (he' : e ≤ (C : ℤ) - 1) :
    Integrable (rowDensity e C h) := by
  by_cases hh : 0 ≤ e + (C : ℤ) - 2
  · exact integrable_rowDensity hC hh he'
  · have heq : e = 1 - (C : ℤ) := by omega
    rw [heq]
    exact integrable_rowDensity_boundary hC

#print axioms integrable_rowDensity_of_lower_bound

end CatalanCore.Uniform.Decay.Machine.RH.Beta
