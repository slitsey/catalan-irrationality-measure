module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row19.Period
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19Values.Actual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ActualParts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Higher19Plane
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row17.Result
public import CatalanCore.Measure.TiedNV
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row19
open Lowner Lowner.Numbers.Box Lowner.Banded.Root Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false



theorem values_checked : ∀j,actualValueCheck KernelCache.certifiedFactory packedNumericTest data j=true :=
  RowChecks.Row19Values.actual_values_checked

theorem rate_proposition : RateAtSolutions data program_checked :=
  rateAtSolutions_of_hornerCheck data program_checked endpoint_checked horner_rate_checked

theorem measure_of_ne : ∀ a b : ℚ, b ≠ 0 →
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(53.661 : ℝ)) <
      |((a : ℝ) * (riemannZeta 3).re + (b : ℝ) * Real.pi ^ 4) - (p : ℝ) / q| :=
  measure_of_actual_parts data ContentBounds.row19 design_eq rate_eq.symm rho_eq.symm
    program_checked cache_checked values_checked
    period_checked rate_proposition Rows.row19_plane_of_numbers

/-- The whole plane. -/
theorem measure (a b : ℚ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(53.661 : ℝ)) <
      |((a : ℝ) * (riemannZeta 3).re + (b : ℝ) * Real.pi ^ 4) - (p : ℝ) / q| := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr rfl)
    have haR : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha
    have h : ((a⁻¹ : ℚ) : ℝ) * ((a : ℝ) * (riemannZeta 3).re + ((0 : ℚ) : ℝ) * Real.pi ^ 4) =
        (riemannZeta 3).re := by
      push_cast
      field_simp
      ring
    refine CatalanCore.Measure.plain_measure_smul (inv_ne_zero ha) (μ' := 5.654) (by norm_num) ?_
    rw [h]
    exact Row17.measure
  · exact measure_of_ne a b hb

#print axioms measure
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row19
