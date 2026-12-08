module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19Parts.PeriodSelectionLiteral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.DependentReceipt
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem period_selection_checked : finiteLeafCheck data.format.geometry (.reW data.format.values.J) (RowPeriod.imageLo data period_dimension .wide) (RowPeriod.imageHi data period_dimension .wide)=true :=
  finiteLeafCheck_of_geometry geometry_matched _ _ (HEq.refl _) _ _ _ _
    (HEq.refl _) (HEq.refl _) period_selection_literal
#print axioms period_selection_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
