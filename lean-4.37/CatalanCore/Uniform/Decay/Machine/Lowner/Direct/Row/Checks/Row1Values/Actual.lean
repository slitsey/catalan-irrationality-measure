module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Values.Numeric
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1EndParts.Base
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1Values
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem actual_values_checked : ∀j,
    actualValueCheck KernelCache.certifiedFactory packedNumericTest RowCases.Row1Ends.row j=true :=
  actualValueChecks_of_literals RowCases.Row1Ends.row Lowner.Banded.Root.Row1.geometry RowChecks.Row1.geometry_matched
    (fun j => Lowner.Banded.Root.Row1.leaves.get j) (HEq.refl _)
    Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi (HEq.refl _) (HEq.refl _)
    guards_checked numeric_checked
#print axioms actual_values_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1Values
