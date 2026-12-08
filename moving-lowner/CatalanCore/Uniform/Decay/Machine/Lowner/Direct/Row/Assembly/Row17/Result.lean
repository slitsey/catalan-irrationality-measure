module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row17.Period
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17Values.Actual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ActualParts
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row17
open Lowner Lowner.Numbers.Box Lowner.Banded.Root Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false



theorem values_checked : ∀j,actualValueCheck KernelCache.certifiedFactory packedNumericTest data j=true :=
  RowChecks.Row17Values.actual_values_checked

theorem rate_proposition : RateAtSolutions data program_checked :=
  rateAtSolutions_of_hornerCheck data program_checked endpoint_checked horner_rate_checked

theorem measure : ∀ᶠ q : ℕ in atTop,∀ p : ℤ,(q:ℝ)^(-(5.654:ℝ)) < |(riemannZeta 3).re-(p:ℝ)/q| :=
  measure_of_actual_parts data ContentBounds.row17 design_eq rate_eq.symm rho_eq.symm
    program_checked cache_checked values_checked
    period_checked rate_proposition Rows.row17_measure_of_numbers

#print axioms measure
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row17
