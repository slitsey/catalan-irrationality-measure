module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row18
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.LeafChecks.Row18.VE
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : certificateLeafCheck 100 RowCases.Row18.kernelCache
    Lowner.Banded.Root.Row18.geometry (.V (.const (3703/3209))) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi
    RowCases.Row18.VE false=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.LeafChecks.Row18.VE
