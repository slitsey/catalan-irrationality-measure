module

public import Mathlib.Data.Nat.Basic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

/-- Outward fixed-scale division, preserving exact zero. -/
def upperQuotient (n d : ℕ) : ℕ := if n=0 then 0 else n/d+1

structure Bounds where
  centre : ℕ
  linear : ℕ
  remainder : ℕ

def Bounds.add (p q : Bounds) : Bounds :=
  ⟨p.centre+q.centre,p.linear+q.linear,p.remainder+q.remainder⟩

def Bounds.mul (scale : ℕ) (p q : Bounds) : Bounds :=
  ⟨upperQuotient (p.centre*q.centre) scale,
    upperQuotient (p.linear*q.centre+p.centre*q.linear) scale,
    upperQuotient (p.centre*q.remainder+q.centre*p.remainder+
      p.linear*q.linear+p.linear*q.remainder+q.linear*p.remainder+p.remainder*q.remainder) scale⟩

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
