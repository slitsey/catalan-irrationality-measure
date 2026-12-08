module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row5Values.Numeric
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row5Parts.GeometryMatched
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row5Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)
#time theorem actual_values_checked : ∀j,
    actualValueCheck KernelCache.certifiedFactory packedNumericTest (data s hs) j=true :=
  actualValueChecks_of_literals (data s hs) Lowner.Banded.Root.Row5.geometry (RowChecks.Row5.geometry_matched s hs)
    (fun j => Lowner.Banded.Root.Row5.leaves.get j) (HEq.refl _)
    Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi (HEq.refl _) (HEq.refl _)
    guards_checked numeric_checked
#print axioms actual_values_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row5Values
