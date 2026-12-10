module

public import Mathlib.Data.Nat.Basic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

/-- Factored denominators avoid rational normalization and repeated Euclidean division. -/
structure Powers where
  a : ℕ := 0
  b : ℕ := 0
  c : ℕ := 0
  d : ℕ := 0
  deriving DecidableEq

def Powers.add (x y : Powers) : Powers := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def Powers.join (x y : Powers) : Powers := ⟨max x.a y.a,max x.b y.b,max x.c y.c,max x.d y.d⟩
def Powers.sub (x y : Powers) : Powers := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def Powers.value (x : Powers) (bases : Powers) : ℕ := bases.a^x.a*bases.b^x.b*bases.c^x.c*bases.d^x.d

def Powers.LE (x y : Powers) : Prop := x.a≤y.a ∧ x.b≤y.b ∧ x.c≤y.c ∧ x.d≤y.d

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
