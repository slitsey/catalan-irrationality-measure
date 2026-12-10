module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FactoryData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row13Inner
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowCacheChecks.Row13Inner
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000
#time theorem cache_checked : KernelCache.cacheCheck RowCases.Row13Inner.kernelCache
    Lowner.Banded.Root.Row13Inner.geometry Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi=true := by decide +kernel
#print axioms cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowCacheChecks.Row13Inner
