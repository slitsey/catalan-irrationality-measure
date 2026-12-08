module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.DependentReceipt
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.ProgramChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row8Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8Ends
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
noncomputable abbrev data := RowCases.Row8Ends.row a ha hb (HelperTables.Row8.helperSlots_for_parameter a ha hb)
#time theorem dimension : (data a ha hb).period.dimension=(data a ha hb).format.dimension := rfl
noncomputable abbrev literalData := data 1 (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true))
noncomputable def leftLo : Fin Lowner.Banded.Root.Row8.n → ℚ := RowPeriod.imageLo literalData (dimension _ _ _) .left
noncomputable def leftHi : Fin Lowner.Banded.Root.Row8.n → ℚ := RowPeriod.imageHi literalData (dimension _ _ _) .left
noncomputable def rightLo : Fin Lowner.Banded.Root.Row8.n → ℚ := RowPeriod.imageLo literalData (dimension _ _ _) .right
noncomputable def rightHi : Fin Lowner.Banded.Root.Row8.n → ℚ := RowPeriod.imageHi literalData (dimension _ _ _) .right
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8Ends
