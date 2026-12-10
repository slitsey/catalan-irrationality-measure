module

public import CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

def gradientMagnitude (delta : ℤ) : List ℕ → List Bounds → List ℤ → ℤ
  | [],_,_ => 0
  | w::ws,b::bs,m::ms => (w : ℤ)*((magnitude b : ℤ)+delta*m)+gradientMagnitude delta ws bs ms
  | _,_,_ => 0

def gradientSignCheck (S delta : ℤ) (positive : Bool) (value : Bounds)
    (weights : List ℕ) (gradients : List Bounds) (masses : List ℤ) : Bool :=
  decide (0<S ∧ 0≤delta ∧
    if positive then delta*gradientMagnitude delta weights gradients masses<value.1*S
    else value.2*S < -delta*gradientMagnitude delta weights gradients masses)

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
