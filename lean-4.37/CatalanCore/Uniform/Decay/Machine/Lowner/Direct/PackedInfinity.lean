module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Concrete
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Kernel
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.InfinityInput
open SolveAux Lowner.Integrals Lowner.Numbers.Box

def packedPacket (p : InfinityInput) (bits : ℕ) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) (level : Bool) : Ball×Ball×Ball :=
  let A := packedArithmetic bits
  p.packet A geometry (A.parameters lo hi) (A.time a h) level

theorem packedPacket_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (p : InfinityInput) (hp : p.Encloses a h (InfinityFactors.fromData (B.family.data x))) (level : Bool) :
    let bs := p.packedPacket bits B.geometry lo hi a h level
    let I := infinityData (B.family.data x) level
    Ball.Encloses a h bs.1 I.numerator ∧ Ball.Encloses a h bs.2.1 I.denominator ∧
      Ball.Encloses a h bs.2.2 I.radicand := by
  let A := packedArithmetic bits
  have H : A.Sound := packedArithmetic_sound bits
  exact Encloses.packet H B lo hi (A.parameters lo hi) x a h hx hrows ha hheads
    (H.parameters lo hi x hx a h) p hp (A.time a h) (H.time a h) level

/-- A concrete packed canceled-critical ball for either finite or infinity
paths; all parameter radii and rounding errors are already included. -/
theorem packedKernel_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (z : Ball) (Z : ℝ → ℂ) (hz : Ball.Encloses a h z Z) :
    Ball.Encloses a h ((packedArithmetic bits).kernelAt B.geometry lo hi z)
      (fun t => ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)).eval (Z t)) :=
  (packedArithmetic_sound bits).kernelAt B lo hi x a h hx hrows ha hheads z Z hz

#print axioms packedPacket_encloses
#print axioms packedKernel_encloses
end CatalanCore.Uniform.Decay.Machine.Direct.InfinityInput
