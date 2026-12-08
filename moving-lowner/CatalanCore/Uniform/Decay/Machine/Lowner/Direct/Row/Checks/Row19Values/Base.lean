module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValuesFromLiterals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FiniteReceipt
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row19Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row19
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
noncomputable abbrev data := RowCases.Row19Ends.row  (HelperTables.Row19.helperSlots_checked)
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19Values
