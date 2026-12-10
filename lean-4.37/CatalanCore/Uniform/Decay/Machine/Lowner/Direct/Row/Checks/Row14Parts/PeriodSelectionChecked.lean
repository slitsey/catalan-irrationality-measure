module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14Parts.PeriodSelectionLiteral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.DependentReceipt
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)
#time theorem period_selection_checked : finiteLeafCheck (data s hs).format.geometry (.reW (data s hs).format.values.J) (RowPeriod.imageLo (data s hs) (period_dimension s hs) .wide) (RowPeriod.imageHi (data s hs) (period_dimension s hs) .wide)=true :=
  finiteLeafCheck_of_geometry (geometry_matched s hs) _ _ (HEq.refl _) _ _ _ _
    (HEq.refl _) (HEq.refl _) (period_selection_literal s hs)
#print axioms period_selection_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
