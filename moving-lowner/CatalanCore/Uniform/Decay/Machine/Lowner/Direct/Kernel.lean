module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Parameters
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelOrder
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Arithmetic
open SolveAux Lowner.Numbers.Box

def kernelAt (A : Arithmetic) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) (z : Ball) : Ball :=
  A.polynomial (A.parameters lo hi) z geometry.kernel

theorem Sound.kernelAt {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    {A : Arithmetic} (H : A.Sound) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (z : Ball) (Z : ℝ → ℂ) (hz : Ball.Encloses a h z Z) :
    Ball.Encloses a h (A.kernelAt B.geometry lo hi z)
      (fun t => ((Lowner.Integrals.canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)).eval (Z t)) :=
  H.kernel B lo hi (A.parameters lo hi) x a h hx hrows ha hheads
    (H.parameters lo hi x hx a h) z Z hz

#print axioms Sound.kernelAt
end CatalanCore.Uniform.Decay.Machine.Direct.Arithmetic
