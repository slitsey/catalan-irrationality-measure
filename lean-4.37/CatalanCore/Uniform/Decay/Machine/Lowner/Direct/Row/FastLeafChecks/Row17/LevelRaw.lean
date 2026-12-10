module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row17
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.FastLeafChecks.Row17.LevelRaw
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : fastCertificateLeafCheck 100 RowCases.Row17.kernelCache
    Lowner.Banded.Root.Row17.geometry (.L) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi
    RowCases.Row17.LevelRaw false=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.FastLeafChecks.Row17.LevelRaw
