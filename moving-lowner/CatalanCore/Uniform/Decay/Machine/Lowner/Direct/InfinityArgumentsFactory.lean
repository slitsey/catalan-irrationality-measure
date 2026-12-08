module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityFactorySound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityArguments
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box Lowner.Numbers.Enclosures.Sheet

def infinityArgumentBalls (bits : ℕ) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) : List Ball :=
  let A := packedArithmetic bits
  (infinityInput bits geometry lo hi).argumentBalls A 2 (A.time a h)

theorem infinityArgumentBalls_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (hx : InBox lo hi x) (a h : ℚ) :
    List.Forall₂ (Ball.Encloses a h) (infinityArgumentBalls bits B.geometry lo hi a h)
      (InfinityInput.argumentFunctions (InfinityFactors.fromData (B.family.data x)) 2) := by
  have hp := infinityInput_encloses bits B lo hi x hx a h
  exact hp.argumentBalls (packedArithmetic_sound bits) ((packedArithmetic_sound bits).time a h) 2

#print axioms infinityArgumentBalls_encloses
end CatalanCore.Uniform.Decay.Machine.Direct
