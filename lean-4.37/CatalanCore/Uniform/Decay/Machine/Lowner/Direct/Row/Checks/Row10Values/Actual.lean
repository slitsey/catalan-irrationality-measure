module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row10Values.Numeric
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row10Parts.GeometryMatched
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row10Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem actual_values_checked : ∀j,
    actualValueCheck KernelCache.certifiedFactory packedNumericTest (data a ha hb) j=true :=
  actualValueChecks_of_literals (data a ha hb) Lowner.Banded.Root.Row10.geometry (RowChecks.Row10.geometry_matched a ha hb)
    (fun j => Lowner.Banded.Root.Row10.leaves.get j) (HEq.refl _)
    Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi (HEq.refl _) (HEq.refl _)
    guards_checked numeric_checked
#print axioms actual_values_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row10Values
