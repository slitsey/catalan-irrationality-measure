module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row13Inner.Period
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerValues.Actual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ActualParts
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
open Lowner Lowner.Numbers.Box Lowner.Banded.Root Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

theorem values_checked : ∀j,actualValueCheck KernelCache.certifiedFactory packedNumericTest (data a ha hb ) j=true :=
  (RowChecks.Row13InnerValues.actual_values_checked a ha hb )

theorem rate_proposition : RateAtSolutions (data a ha hb ) (program_checked a ha hb ) :=
  rateAtSolutions_of_hornerCheck (data a ha hb ) (program_checked a ha hb ) (endpoint_checked a ha hb ) (horner_rate_checked a ha hb )

include ha hb  in
theorem measure : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(89.342 : ℝ)) < |(3 * hurwitzTail2 ((a : ℚ)/5) - 7 * Real.pi ^ 2 / 6) - (p:ℝ)/q| :=
  measure_of_actual_parts (data a ha hb ) ContentBounds.row13Inner (design_eq a ha hb ) rate_eq.symm rho_eq.symm
    (program_checked a ha hb ) (cache_checked a ha hb ) (values_checked a ha hb )
    (period_checked a ha hb ) (rate_proposition a ha hb ) (fun N h => Rows.row13_measure_of_numbers a ha hb N h)

#print axioms measure
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
