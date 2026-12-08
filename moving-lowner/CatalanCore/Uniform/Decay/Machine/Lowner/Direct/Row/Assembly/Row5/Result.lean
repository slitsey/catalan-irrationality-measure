module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row5.Period
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row5Values.Actual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ActualParts
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row5
open Lowner Lowner.Numbers.Box Lowner.Banded.Root Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)

theorem values_checked : ∀j,actualValueCheck KernelCache.certifiedFactory packedNumericTest (data s hs) j=true :=
  (RowChecks.Row5Values.actual_values_checked s hs)

theorem rate_proposition : RateAtSolutions (data s hs) (program_checked s hs) :=
  rateAtSolutions_of_hornerCheck (data s hs) (program_checked s hs) (endpoint_checked s hs) (horner_rate_checked s hs)

include hs in
theorem measure : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.047 : ℝ)) < |(if s = 1/3 then chi3L2 + 2 * Real.pi ^ 2 / 27 else chi3L2 - 2 * Real.pi ^ 2 / 27) - (p:ℝ)/q| :=
  measure_of_actual_parts (data s hs) ContentBounds.row5 (design_eq s hs) rate_eq.symm rho_eq.symm
    (program_checked s hs) (cache_checked s hs) (values_checked s hs)
    (period_checked s hs) (rate_proposition s hs) (Rows.row5_measure_of_numbers s hs)

#print axioms measure
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row5
