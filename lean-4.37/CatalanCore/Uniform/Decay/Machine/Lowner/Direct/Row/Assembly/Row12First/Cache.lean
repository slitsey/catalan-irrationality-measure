module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row12First.Structure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HEqTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem cache_checked : factoryCacheCheck KernelCache.certifiedFactory (data a ha hb )=true :=
  cacheCheck_of_literals (data a ha hb ) Lowner.Banded.Root.Row12First.geometry (RowChecks.Row12First.geometry_matched a ha hb )
    Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi (HEq.refl _) (HEq.refl _)
    RowCacheChecks.Row12First.cache_checked

#print axioms cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
