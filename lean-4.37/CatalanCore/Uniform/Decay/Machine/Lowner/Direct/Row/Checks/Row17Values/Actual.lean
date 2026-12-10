module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17Values.Numeric
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17Parts.GeometryMatched
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem actual_values_checked : ∀j,
    actualValueCheck KernelCache.certifiedFactory packedNumericTest (data) j=true :=
  actualValueChecks_of_literals (data) Lowner.Banded.Root.Row17.geometry RowChecks.Row17.geometry_matched
    (fun j => Lowner.Banded.Root.Row17.leaves.get j) (HEq.refl _)
    Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi (HEq.refl _) (HEq.refl _)
    guards_checked numeric_checked
#print axioms actual_values_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17Values
