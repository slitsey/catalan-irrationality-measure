module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FactoryData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row5
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowCacheChecks.Row5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000
#time theorem cache_checked : KernelCache.cacheCheck RowCases.Row5.kernelCache
    Lowner.Banded.Root.Row5.geometry Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi=true := by decide +kernel
#print axioms cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowCacheChecks.Row5
