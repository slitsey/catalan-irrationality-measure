module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.PackedInfinity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux

/-- Geometry is evaluated over its original parameter box. -/
def infinityInput (bits : ℕ) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) : InfinityInput :=
  let A := packedArithmetic bits
  let parameters := A.parameters lo hi
  { xi := parameters geometry.xiIndex
    eta := parameters geometry.etaIndex
    amplitude := A.scalar parameters geometry.A.re
    roots := geometry.branchIndices.map parameters
    poles := (geometry.simpleHeads++[1,geometry.e]).map (fun q => A.rational q) }

/-- Numerator K, denominator D and radicand S for phase=false, level=true. -/
def infinityBalls (bits : ℕ) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) (level : Bool) : Ball×Ball×Ball :=
  (infinityInput bits geometry lo hi).packedPacket bits geometry lo hi a h level

end CatalanCore.Uniform.Decay.Machine.Direct
