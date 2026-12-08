module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.DependentReceipt
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux
theorem periodCover_of_geometry {g h : GeometryFormat} (hg : g=h) {n : ℕ}
    (coords : Fin g.unknownCount → Scalar n) (coords' : Fin h.unknownCount → Scalar n)
    (hcoords : HEq coords coords') (equations : List (Scalar n))
    (hc : Signs.expressionCoverCheck (h.characteristicRows.map (SolveAux.Period.substitute coords')) equations=true) :
    Signs.expressionCoverCheck (g.characteristicRows.map (SolveAux.Period.substitute coords)) equations=true := by
  cases hg
  cases hcoords
  exact hc
#print axioms periodCover_of_geometry
end CatalanCore.Uniform.Decay.Machine.Direct
