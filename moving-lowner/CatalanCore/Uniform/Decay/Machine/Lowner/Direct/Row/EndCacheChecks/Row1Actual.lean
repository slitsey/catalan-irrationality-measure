module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndCacheChecks.Boxes
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FactoryData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row1Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.EndCacheChecks.Row1Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000
theorem left_cache_checked : KernelCache.cacheCheck RowCases.Row1Ends.leftCache Lowner.Banded.Root.Row1.geometry
    (boxLo RowCases.Row1.period .left) (boxHi RowCases.Row1.period .left)=true := by decide +kernel
theorem right_cache_checked : KernelCache.cacheCheck RowCases.Row1Ends.rightCache Lowner.Banded.Root.Row1.geometry
    (boxLo RowCases.Row1.period .right) (boxHi RowCases.Row1.period .right)=true := by decide +kernel
#print axioms left_cache_checked
#print axioms right_cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.EndCacheChecks.Row1Actual
