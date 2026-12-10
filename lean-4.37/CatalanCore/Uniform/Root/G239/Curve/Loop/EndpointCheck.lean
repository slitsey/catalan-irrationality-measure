module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightArithmetic
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

def endpointBetweenCheck (scale : ℕ) (p : Kernel.Poly) (lo hi den : ℕ) : Bool :=
  let v := (readIntegers p.width p.count p.packed.1).sum
  decide (0<scale ∧ 0<den ∧ ((lo*2*scale:ℕ):ℤ)<(den:ℤ)*v ∧
    (den:ℤ)*v<((hi*2*scale:ℕ):ℤ))
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
