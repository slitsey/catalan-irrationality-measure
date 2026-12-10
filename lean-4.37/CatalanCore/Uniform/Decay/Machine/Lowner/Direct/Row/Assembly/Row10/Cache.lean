module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row10.Structure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HEqTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row10
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem cache_checked : factoryCacheCheck KernelCache.certifiedFactory (data a ha hb)=true :=
  cacheCheck_of_literals (data a ha hb) Lowner.Banded.Root.Row10.geometry (RowChecks.Row10.geometry_matched a ha hb)
    Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi (HEq.refl _) (HEq.refl _)
    RowCacheChecks.Row10.cache_checked

#print axioms cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row10
