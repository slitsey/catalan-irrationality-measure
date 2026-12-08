module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.PeriodSelectionLiteral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.DependentReceipt
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem period_selection_checked : finiteLeafCheck (data a ha hb ).format.geometry (.reW (data a ha hb ).format.values.J) (RowPeriod.imageLo (data a ha hb ) (period_dimension a ha hb ) .wide) (RowPeriod.imageHi (data a ha hb ) (period_dimension a ha hb ) .wide)=true :=
  finiteLeafCheck_of_geometry (geometry_matched a ha hb ) _ _ (HEq.refl _) _ _ _ _
    (HEq.refl _) (HEq.refl _) (period_selection_literal a ha hb )
#print axioms period_selection_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
