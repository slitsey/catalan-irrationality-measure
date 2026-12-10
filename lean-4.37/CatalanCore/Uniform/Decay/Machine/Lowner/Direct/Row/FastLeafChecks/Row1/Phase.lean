module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortTiming
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.FastLeafChecks.Row1.Phase
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : fastCertificateLeafCheck 100 RowCases.Row1.kernelCache
    Lowner.Banded.Root.Row1.geometry (.imPhaseInf) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi
    RowCases.Row1.Phase true=true := by exact InfinityShortTiming.phase_checked
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.FastLeafChecks.Row1.Phase
