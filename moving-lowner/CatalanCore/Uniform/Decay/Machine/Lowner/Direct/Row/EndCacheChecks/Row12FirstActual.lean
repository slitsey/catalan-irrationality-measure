module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row12FirstEnds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.EndCacheChecks.Row12FirstActual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000
theorem left_cache_checked : KernelCache.cacheCheck RowCases.Row12FirstEnds.leftCache Lowner.Banded.Root.Row12First.geometry
    (PeriodLiterals.restoredLo RowCases.Row12FirstEnds.period false) (PeriodLiterals.restoredHi RowCases.Row12FirstEnds.period false)=true := by decide +kernel
theorem right_cache_checked : KernelCache.cacheCheck RowCases.Row12FirstEnds.rightCache Lowner.Banded.Root.Row12First.geometry
    (PeriodLiterals.restoredLo RowCases.Row12FirstEnds.period true) (PeriodLiterals.restoredHi RowCases.Row12FirstEnds.period true)=true := by decide +kernel
#print axioms left_cache_checked
#print axioms right_cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.EndCacheChecks.Row12FirstActual
