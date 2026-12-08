module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open Finset

/-- A short atanh series gives rational certificates for normalized logarithms. -/
theorem log_two_bounds : (6931471805:ℝ)/10000000000 ≤ Real.log 2 ∧ Real.log 2 ≤ 6931471806/10000000000 := by
  have h := Real.sum_range_sub_log_div_le (x := (1:ℝ)/3) (by norm_num) 12
  have he : (1+(1:ℝ)/3)/(1-(1:ℝ)/3) = 2 := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  constructor <;> linarith [hh.1,hh.2]

end CatalanCore.Uniform.Decay.Machine.Lowner.Energy

