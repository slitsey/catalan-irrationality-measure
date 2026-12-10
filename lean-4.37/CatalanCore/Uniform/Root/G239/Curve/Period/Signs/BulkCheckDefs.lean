module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.LeftZeroData
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.LeftTwoData
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.RightTwoData

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
open CatalanCore.Uniform.Decay.Machine.Direct
open Unit

def checkedInput (coords : List ℤ) (approximation inverse : Kernel.Poly) : Bool :=
  unitCheck unitBases 1024 unitNormalized coords unitPath approximation inverse unitThresholds &&
    decide (approximation.integerMass ≤ 3*unitScale ∧ inverse.integerMass ≤ 3*unitScale)

end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
