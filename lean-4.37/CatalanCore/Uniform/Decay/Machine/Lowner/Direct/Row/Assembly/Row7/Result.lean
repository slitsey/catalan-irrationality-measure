module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row7.Period
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row7Values.Actual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ActualParts
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row7
open Lowner Lowner.Numbers.Box Lowner.Banded.Root Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)

theorem values_checked : ∀j,actualValueCheck KernelCache.certifiedFactory packedNumericTest (data s hs) j=true :=
  (RowChecks.Row7Values.actual_values_checked s hs)

theorem rate_proposition : RateAtSolutions (data s hs) (program_checked s hs) :=
  rateAtSolutions_of_hornerCheck (data s hs) (program_checked s hs) (endpoint_checked s hs) (horner_rate_checked s hs)

theorem third_measure : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (1/6) - (p : ℝ)/q| :=
  measure_of_actual_parts (data (1/3) (Or.inl rfl)) ContentBounds.row7 (design_eq (1/3) (Or.inl rfl)) rate_eq.symm rho_eq.symm
    (program_checked (1/3) (Or.inl rfl)) (cache_checked (1/3) (Or.inl rfl)) (values_checked (1/3) (Or.inl rfl))
    (period_checked (1/3) (Or.inl rfl)) (rate_proposition (1/3) (Or.inl rfl)) Rows.row7Third_measure_of_numbers

#print axioms third_measure

theorem twoThirds_measure : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (5/6) - (p : ℝ)/q| :=
  measure_of_actual_parts (data (2/3) (Or.inr rfl)) ContentBounds.row7 (design_eq (2/3) (Or.inr rfl)) rate_eq.symm rho_eq.symm
    (program_checked (2/3) (Or.inr rfl)) (cache_checked (2/3) (Or.inr rfl)) (values_checked (2/3) (Or.inr rfl))
    (period_checked (2/3) (Or.inr rfl)) (rate_proposition (2/3) (Or.inr rfl)) Rows.row7TwoThirds_measure_of_numbers

#print axioms twoThirds_measure
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row7
