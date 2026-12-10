module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14Values.Numeric
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14Parts.GeometryMatched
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
#time theorem actual_values_checked : ∀j,
    actualValueCheck KernelCache.certifiedFactory packedNumericTest (data s hs) j=true :=
  actualValueChecks_of_literals (data s hs) Lowner.Banded.Root.Row14.geometry (RowChecks.Row14.geometry_matched s hs)
    (fun j => Lowner.Banded.Root.Row14.leaves.get j) (HEq.refl _)
    Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi (HEq.refl _) (HEq.refl _)
    guards_checked numeric_checked
#print axioms actual_values_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14Values
