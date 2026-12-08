module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row17
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.LeafChecks.Row17.HeightProbeRight
open Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem checked : certificateLeafCheck 100 RowCases.Row17.kernelCache
    Lowner.Banded.Root.Row17.geometry (.imW (.param 3)) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi
    RowCases.Row17.HeightProbeRight true=true := by decide +kernel
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.LeafChecks.Row17.HeightProbeRight
