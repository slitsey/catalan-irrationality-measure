module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row16
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.LeafChecks.Row16.VHead1
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : certificateLeafCheck 100 RowCases.Row16.kernelCache
    Lowner.Banded.Root.Row16.geometry (.V (.const (-23653/158710))) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi
    RowCases.Row16.VHead1 false=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.LeafChecks.Row16.VHead1
