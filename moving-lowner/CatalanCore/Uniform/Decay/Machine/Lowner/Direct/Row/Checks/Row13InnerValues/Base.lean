module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValuesFromLiterals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FiniteReceipt
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row13InnerEnds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row13Inner
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13InnerValues
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
noncomputable abbrev data := RowCases.Row13InnerEnds.row a ha hb (HelperTables.Row13Inner.helperSlots_for_parameter a ha hb)
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13InnerValues
