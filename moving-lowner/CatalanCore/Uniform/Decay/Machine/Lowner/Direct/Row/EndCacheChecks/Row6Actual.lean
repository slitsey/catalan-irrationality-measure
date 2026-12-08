module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.PeriodChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row6Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.EndCacheChecks.Row6Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000
theorem left_cache_checked : KernelCache.cacheCheck RowCases.Row6Ends.leftCache Lowner.Banded.Root.Row6.geometry
    (PeriodLiterals.restoredLo RowCases.Row6Ends.period false) (PeriodLiterals.restoredHi RowCases.Row6Ends.period false)=true := by decide +kernel
theorem right_cache_checked : KernelCache.cacheCheck RowCases.Row6Ends.rightCache Lowner.Banded.Root.Row6.geometry
    (PeriodLiterals.restoredLo RowCases.Row6Ends.period true) (PeriodLiterals.restoredHi RowCases.Row6Ends.period true)=true := by decide +kernel
#print axioms left_cache_checked
#print axioms right_cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.EndCacheChecks.Row6Actual
