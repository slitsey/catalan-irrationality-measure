module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Compact
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FixedBounds
public import Mathlib.Data.Nat.Log

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

def Poly.readDepth (p : Poly) : ℕ := if p.pole=0 then 0 else (2*p.pole).log2+1

def Poly.stateCheck (width : ℕ) (p : Poly) : Bool :=
  decide (2<width ∧ 2*p.pole<2^p.readDepth ∧ p.cap<2^(width-2))

def Poly.normUpper (bases : Powers) (scale : ℕ) (p : Poly) : ℕ :=
  upperQuotient (p.cap*scale) (p.denominator.value bases)

def Poly.massUpper (bases : Powers) (width scale : ℕ) (p : Poly) : ℕ :=
  if p.cap=0 then 0 else
    upperQuotient (Kernel.signedMass width p.readDepth p.numerator*scale) (p.denominator.value bases)

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
