module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row1.Structure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HEqTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row1
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
#time theorem cache_checked : factoryCacheCheck KernelCache.certifiedFactory data=true :=
  cacheCheck_of_literals data Lowner.Banded.Root.Row1.geometry RowChecks.Row1.geometry_matched
    Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi (HEq.refl _) (HEq.refl _)
    RowCacheChecks.Row1.cache_checked

#print axioms cache_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row1
