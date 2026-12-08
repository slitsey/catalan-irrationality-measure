module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row10.Period
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row10Values.Actual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ActualParts
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row10
open Lowner Lowner.Numbers.Box Lowner.Banded.Root Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

theorem values_checked : ∀j,actualValueCheck KernelCache.certifiedFactory packedNumericTest (data a ha hb) j=true :=
  (RowChecks.Row10Values.actual_values_checked a ha hb)

theorem rate_proposition : RateAtSolutions (data a ha hb) (program_checked a ha hb) :=
  rateAtSolutions_of_hornerCheck (data a ha hb) (program_checked a ha hb) (endpoint_checked a ha hb) (horner_rate_checked a ha hb)

include ha hb in
theorem measure : ∀ (T : ℚ),T≠0 → T≠-1 → ∀ᶠ q : ℕ in atTop,∀ p : ℤ,
      (q:ℝ)^(-(669.271:ℝ)) < |(hurwitzTail2 ((a:ℚ)/5)+((T:ℝ)/3-1/6)*Real.pi^2)-(p:ℝ)/q| :=
  measure_of_actual_parts (data a ha hb) ContentBounds.row10 (design_eq a ha hb) rate_eq.symm rho_eq.symm
    (program_checked a ha hb) (cache_checked a ha hb) (values_checked a ha hb)
    (period_checked a ha hb) (rate_proposition a ha hb) (Rows.row10_measure_of_numbers a ha hb)

#print axioms measure
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row10
