module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactNorm
public import CatalanCore.Uniform.Root.G239.Curve.Loop.QuarticSource

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

/-- The derivative is6-(8+16i)(s-1/2); both input seeds have denominator2S. -/
def integrandValue (bases : Powers) (width : ℕ) (u v : Kernel.Poly) : Poly :=
  let U := Poly.input width u ⟨1,0,0,1⟩
  let V := Poly.input width v ⟨1,0,0,1⟩
  let derivative := (Poly.constant (6,0)).add bases width
    ((Poly.constant (-8,-16)).mul (Poly.halfCoordinate width))
  derivative.mul (U.add bases width V.neg)

/-- Only coefficient inputs are stored. The signed weighted integral is computed directly. -/
def integralRounded (width : ℕ) (p : Poly) : ℤ × ℤ :=
  Kernel.weighted width p.pole p.denominator.a 0 1 1 (2^p.readDepth) 0 p.numerator.1 p.numerator.2

def integralSignCheck (bases : Powers) (width : ℕ) (u v : Kernel.Poly)
    (positive : Bool) (num den : ℕ) : Bool :=
  let p := integrandValue bases width u v
  let value := (integralRounded width p).1
  u.valid && v.valid && p.stateCheck width &&
    decide (bases.a = 2 ∧ 0 < bases.d ∧ p.denominator.b = 0 ∧ p.denominator.c = 0 ∧
      p.denominator.d = 1 ∧ 0 < den ∧
      (if positive then value*(den : ℤ) ≤ -((num*bases.d : ℕ) : ℤ)
        else ((num*bases.d : ℕ) : ℤ) ≤ value*(den : ℤ)))

end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
