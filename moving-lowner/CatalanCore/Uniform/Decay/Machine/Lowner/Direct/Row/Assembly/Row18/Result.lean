module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row18.Period
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row18Values.Actual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ActualParts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Higher18Plane
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row17.Result
public import CatalanCore.Measure.TiedNV
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row16.Result
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row18
open Lowner Lowner.Numbers.Box Lowner.Banded.Root Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false



theorem values_checked : ∀j,actualValueCheck KernelCache.certifiedFactory packedNumericTest data j=true :=
  RowChecks.Row18Values.actual_values_checked

theorem rate_proposition : RateAtSolutions data program_checked :=
  rateAtSolutions_of_hornerCheck data program_checked endpoint_checked horner_rate_checked

theorem measure_of_ne : ∀ a b : ℚ, a ≠ 0 → b ≠ 0 →
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(149.965 : ℝ)) <
      |((a : ℝ) * (riemannZeta 3).re + (b : ℝ) * Real.pi ^ 2) - (p : ℝ) / q| :=
  measure_of_actual_parts data ContentBounds.row18 design_eq rate_eq.symm rho_eq.symm
    program_checked cache_checked values_checked
    period_checked rate_proposition Rows.row18_plane_of_numbers

/-- The whole plane. -/
theorem measure (a b : ℚ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(149.965 : ℝ)) <
      |((a : ℝ) * (riemannZeta 3).re + (b : ℝ) * Real.pi ^ 2) - (p : ℝ) / q| := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr rfl)
    have haR : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha
    have h : ((a⁻¹ : ℚ) : ℝ) * ((a : ℝ) * (riemannZeta 3).re + ((0 : ℚ) : ℝ) * Real.pi ^ 2) =
        (riemannZeta 3).re := by
      push_cast
      field_simp
      ring
    refine CatalanCore.Measure.plain_measure_smul (inv_ne_zero ha) (μ' := 5.654) (by norm_num) ?_
    rw [h]
    exact Row17.measure
  · by_cases ha : a = 0
    · subst ha
      have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
      have h : (((6 * b)⁻¹ : ℚ) : ℝ) * (((0 : ℚ) : ℝ) * (riemannZeta 3).re + (b : ℝ) * Real.pi ^ 2) =
          CatalanCore.Uniform.Zeta2FirstTale.zeta2 := by
        unfold CatalanCore.Uniform.Zeta2FirstTale.zeta2
        push_cast
        field_simp
        ring
      refine CatalanCore.Measure.plain_measure_smul (r := (6 * b)⁻¹) (inv_ne_zero (mul_ne_zero (by norm_num) hb))
        (μ' := 5.895) (by norm_num) ?_
      rw [h]
      exact Row16.measure
    · exact measure_of_ne a b ha hb

#print axioms measure
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row18
