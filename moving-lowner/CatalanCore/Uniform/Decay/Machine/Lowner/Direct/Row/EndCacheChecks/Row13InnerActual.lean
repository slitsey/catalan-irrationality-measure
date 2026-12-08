module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row13InnerEnds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.EndCacheChecks.Row13InnerActual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000
theorem left_cache_checked : KernelCache.cacheCheck RowCases.Row13InnerEnds.leftCache Lowner.Banded.Root.Row13Inner.geometry
    (PeriodLiterals.restoredLo RowCases.Row13InnerEnds.period false) (PeriodLiterals.restoredHi RowCases.Row13InnerEnds.period false)=true := by decide +kernel
theorem right_cache_checked : KernelCache.cacheCheck RowCases.Row13InnerEnds.rightCache Lowner.Banded.Root.Row13Inner.geometry
    (PeriodLiterals.restoredLo RowCases.Row13InnerEnds.period true) (PeriodLiterals.restoredHi RowCases.Row13InnerEnds.period true)=true := by decide +kernel
#print axioms left_cache_checked
#print axioms right_cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.EndCacheChecks.Row13InnerActual
