module

public import Mathlib.Data.Int.Basic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Laurent

abbrev Coefficient := ℤ × ℤ
abbrev Coefficients := List Coefficient

def addCoefficient (a b : Coefficient) : Coefficient := (a.1+b.1,a.2+b.2)
def mulCoefficient (a b : Coefficient) : Coefficient :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

def add : Coefficients → Coefficients → Coefficients
  | [], q => q
  | a::p, q => match q with
    | [] => a::p
    | b::q => addCoefficient a b :: add p q

def scale (a : Coefficient) (p : Coefficients) : Coefficients :=
  p.map (mulCoefficient a)

/-- Ordinary convolution, structurally recursive on the first coefficient list. -/
def multiply : Coefficients → Coefficients → Coefficients
  | [], _ => []
  | a::p, q => add (scale a q) ((0,0)::multiply p q)

def mass : Coefficients → ℕ
  | [] => 0
  | a::p => a.1.natAbs+a.2.natAbs+mass p

/-- A checked product may be shared by all later rows through its literal result. -/
def productCheck (p q result : Coefficients) : Bool := multiply p q == result

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Laurent
