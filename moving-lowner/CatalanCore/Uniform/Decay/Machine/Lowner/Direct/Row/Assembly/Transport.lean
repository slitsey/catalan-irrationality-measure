module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly
open Lowner Lowner.Numbers.Box SolveAux

theorem cacheCheck_of_geometry_eq (cache : KernelCache) {g h : GeometryFormat} (e : g=h)
    (lo hi : Fin g.unknownCount→ℚ)
    (hc : KernelCache.cacheCheck cache h
      (fun j=>lo (Fin.cast (congrArg GeometryFormat.unknownCount e).symm j))
      (fun j=>hi (Fin.cast (congrArg GeometryFormat.unknownCount e).symm j))=true) :
    KernelCache.cacheCheck cache g lo hi=true := by
  cases e
  exact hc

#print axioms cacheCheck_of_geometry_eq
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly
