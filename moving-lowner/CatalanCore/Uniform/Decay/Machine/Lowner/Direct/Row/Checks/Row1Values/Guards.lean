module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValuesFromLiterals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row1
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1Values
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem guards_checked : (List.finRange 10).all (fun j =>
    integralBoxCheck (RowCases.Row1.integrals j) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi &&
    leafSelectionCheck Lowner.Banded.Root.Row1.geometry (Lowner.Banded.Root.Row1.leaves.get j)
      Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi)=true := by decide +kernel
#print axioms guards_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1Values
