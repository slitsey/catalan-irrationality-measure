module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.GeometryTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Numbers.Box

theorem finiteLeafCheck_of_geometry {g h : GeometryFormat} (hg : g=h)
    (leaf : ValueLeaf g.unknownCount) (leaf' : ValueLeaf h.unknownCount) (hl : HEq leaf leaf')
    (lo hi : Fin g.unknownCount → ℚ) (lo' hi' : Fin h.unknownCount → ℚ)
    (hlo : HEq lo lo') (hhi : HEq hi hi') (hc : finiteLeafCheck h leaf' lo' hi'=true) :
    finiteLeafCheck g leaf lo hi=true := by
  cases hg
  cases hl
  cases hlo
  cases hhi
  exact hc
#print axioms finiteLeafCheck_of_geometry
end CatalanCore.Uniform.Decay.Machine.Direct
