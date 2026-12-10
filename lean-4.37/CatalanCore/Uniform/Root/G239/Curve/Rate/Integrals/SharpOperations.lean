module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Jet
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def centreNormalize (bases : Powers) (width scale : ℕ) (p : Jet) : Jet :=
  if p.centre.stateCheck width then
    {p with bounds := {p.bounds with centre := p.centre.massUpper bases width scale}}
  else p

def selectedNormalize (bases : Powers) (width scale limit : ℕ) (p : Jet) : Jet :=
  if p.centre.pole ≤ limit then p.normalize bases width scale else centreNormalize bases width scale p

def sharpOperations (n : ℕ) (bases : Powers) (width scale limit : ℕ) : Operations Jet where
  constant := (Jet.operations n bases width scale).constant
  add := fun a b => selectedNormalize bases width scale limit (a.add bases width b)
  neg := Jet.neg
  mul := fun a b => selectedNormalize bases width scale limit (a.mul bases width scale b)
  coordinate := (Jet.operations n bases width scale).coordinate
  normalize := Jet.normalize bases width scale

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
