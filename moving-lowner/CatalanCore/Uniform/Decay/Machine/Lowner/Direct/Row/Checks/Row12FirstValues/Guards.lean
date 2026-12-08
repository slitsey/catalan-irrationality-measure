module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row12FirstValues.Base
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12FirstValues
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem guards_checked : (List.finRange 14).all (fun j =>
    integralBoxCheck (RowCases.Row12First.integrals j) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi &&
    leafSelectionCheck Lowner.Banded.Root.Row12First.geometry (Lowner.Banded.Root.Row12First.leaves.get j)
      Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi)=true := by decide +kernel
#print axioms guards_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12FirstValues
