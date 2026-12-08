module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row1.Period
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Values.Actual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.LegacyRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ScientificRate
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row1
open Lowner Lowner.Numbers.Box Lowner.Banded.Root Filter
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem values_checked : ∀j,actualValueCheck KernelCache.certifiedFactory packedNumericTest data j=true :=
  RowChecks.Row1Values.actual_values_checked

theorem checked : data.check checkers=true :=
  check_of_parts data cache_checked program_checked values_checked period_checked endpoint_checked rate_checked

theorem rate_proposition : RateAtSolutions data program_checked :=
  rateAtSolutions_of_check data program_checked endpoint_checked rate_checked

theorem measure : ∀ᶠ q : ℕ in atTop,∀p : ℤ,
    (q:ℝ)^(-(12.839:ℝ)) < |CatalanFrames.P6.chi3L2-(p:ℝ)/q| :=
  measure_of_scientific_parts data ContentBounds.row1 design_eq rate_eq.symm rho_eq.symm
    program_checked cache_checked (data.check_components checkers checked).values
    (data.check_components checkers checked).period rate_proposition Rows.row1_measure_of_numbers

#print axioms checked
#print axioms measure
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row1
