module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row14.Structure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HEqTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)

#time theorem cache_checked : factoryCacheCheck KernelCache.certifiedFactory (data s hs)=true :=
  cacheCheck_of_literals (data s hs) Lowner.Banded.Root.Row14.geometry (RowChecks.Row14.geometry_matched s hs)
    Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi (HEq.refl _) (HEq.refl _)
    RowCacheChecks.Row14.cache_checked

#print axioms cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14
