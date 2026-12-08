module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19Values.Base
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem guards_checked : (List.finRange 9).all (fun j =>
    integralBoxCheck (RowCases.Row19.integrals j) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi &&
    leafSelectionCheck Lowner.Banded.Root.Row19.geometry (Lowner.Banded.Root.Row19.leaves.get j)
      Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi)=true := by decide +kernel
#print axioms guards_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19Values
