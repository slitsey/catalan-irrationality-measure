module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Backend
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row1
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.InfinityShortTiming
open Lowner.Banded.Root
set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000
#time theorem level_checked : packedNumericTest RowCases.Row1.LevelRaw
    (KernelCache.fastFactors 100 RowCases.Row1.kernelCache Row1.geometry .L Row1.boxLo Row1.boxHi)
    false false ⟨RowCases.Row1.LevelRaw.target.1,RowCases.Row1.LevelRaw.target.2⟩=true := by
  decide +kernel
#time theorem phase_checked : packedNumericTest RowCases.Row1.Phase
    (KernelCache.fastFactors 100 RowCases.Row1.kernelCache Row1.geometry .imPhaseInf Row1.boxLo Row1.boxHi)
    true false ⟨RowCases.Row1.Phase.target.1,RowCases.Row1.Phase.target.2⟩=true := by
  decide +kernel
#print axioms level_checked
#print axioms phase_checked
end CatalanCore.Uniform.Decay.Machine.Direct.InfinityShortTiming




