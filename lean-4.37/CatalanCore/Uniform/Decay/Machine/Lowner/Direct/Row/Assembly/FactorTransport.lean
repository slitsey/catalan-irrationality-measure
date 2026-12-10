module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly
open Lowner Lowner.Numbers.Box SolveAux

theorem factorTest_of_geometry {g h : GeometryFormat} (hg : g=h)
    (bits : ℕ) (cache : KernelCache)
    (leaf : ValueLeaf g.unknownCount) (leaf' : ValueLeaf h.unknownCount) (hl : HEq leaf leaf')
    (lo hi : Fin g.unknownCount→ℚ) (lo' hi' : Fin h.unknownCount→ℚ)
    (hlo : HEq lo lo') (hhi : HEq hi hi')
    (test : (PieceCertificate→RowFactorTriple)→Bool)
    (hc : test (KernelCache.fastFactors bits cache h leaf' lo' hi')=true) :
    test (KernelCache.fastFactors bits cache g leaf lo hi)=true := by
  cases hg
  cases hl
  cases hlo
  cases hhi
  exact hc

#print axioms factorTest_of_geometry
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly
