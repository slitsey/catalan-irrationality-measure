module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14Parts.PeriodWideFamilyChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)
#time theorem period_wide_algebra_checked : (data s hs).format.algebraCheck (RowPeriod.imageLo (data s hs) (period_dimension s hs) .wide) (RowPeriod.imageHi (data s hs) (period_dimension s hs) .wide)=true :=
  format_check_of_parts _ _ _ (top_checked s hs) (data s hs).shape.common_checked
    (receipt_of_eq (family_matched s hs) (fun f => f.algebraCheck (RowPeriod.imageLo (data s hs) (period_dimension s hs) .wide) (RowPeriod.imageHi (data s hs) (period_dimension s hs) .wide)) (period_wide_family_checked s hs))
#print axioms period_wide_algebra_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
