module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PackedV
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
open CatalanCore.Uniform.Decay.Machine.Direct

def alternatingSum : List ℤ → ℤ
  | [] => 0
  | a::xs => a-alternatingSum xs

def anchorNumerator (p : Kernel.Poly) : ℤ :=
  -alternatingSum (offsetDigits p.width p.count p.packed.2)

def anchorCheck (scale : ℕ) (p : Kernel.Poly) (positive : Bool) (num den : ℕ) : Bool :=
  decide (p.bits=0 ∧ p.pole%2=1 ∧ 0<scale ∧ 0<den ∧
    (num : ℤ)*2*scale ≤ (if positive then anchorNumerator p else -anchorNumerator p)*den)
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
