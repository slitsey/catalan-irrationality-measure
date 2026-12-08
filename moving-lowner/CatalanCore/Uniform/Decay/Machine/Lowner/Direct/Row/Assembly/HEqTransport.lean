module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly
open Lowner Lowner.Numbers.Box SolveAux

theorem cacheCheck_of_literals (r : CertifiedRowData) (g : GeometryFormat)
    (hg : r.format.geometry=g) (lo hi : Fin g.unknownCount→ℚ)
    (hlo : HEq r.lo lo) (hhi : HEq r.hi hi)
    (h : KernelCache.cacheCheck r.kernelCache g lo hi=true) :
    factoryCacheCheck KernelCache.certifiedFactory r=true := by
  cases hg
  cases hlo
  cases hhi
  simpa only [factoryCacheCheck,KernelCache.certifiedFactory_cacheCheck] using h
#print axioms cacheCheck_of_literals
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly
