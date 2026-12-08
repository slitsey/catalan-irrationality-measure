module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValuesFromLiterals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FiniteReceipt
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row14Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row14
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)
noncomputable abbrev data := RowCases.Row14Ends.row s hs (HelperTables.Row14.helperSlots_for_parameter s hs)
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14Values
