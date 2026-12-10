module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.WeightedHalfArithmetic
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Jet

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def joinedHalfUpper (bases : Powers) (width scale : ℕ) (p q : Jet) : ℤ :=
  weightedHalfUpper false bases width scale p.centre + weightedHalfUpper true bases width scale q.centre +
    (((List.zipWith (joinedHalfAbsUpper bases width scale) p.first q.first).sum : ℕ) : ℤ) +
    ((upperQuotient (p.bounds.remainder+q.bounds.remainder) 2 : ℕ) : ℤ)

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

