module
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple

/-- Two simple arithmetic arms with an alternating suffix and a closed probe. -/
structure Parameters where
  c : ℚ
  g : ℚ
  c_pos : 0 < c
  g_pos : 0 < g

namespace Parameters
variable (p : Parameters)
def a : ℚ := 1+p.c
def e : ℚ := 1+2*p.c
def k : ℚ := p.a-p.g
def b : ℚ := p.a*p.g+p.c^2/2
def d : ℚ := p.c^2*(p.a+p.g)/2
noncomputable def charges : List (ℝ × ℝ) := [(-(p.g:ℝ),-1),(0,-2),(1,1/2),((p.e:ℝ),1/2)]
noncomputable def P (z : ℝ) : ℝ := z^2*(z+p.g)
noncomputable def q (z : ℝ) : ℝ := (z-1)*(z-p.e)
noncomputable def n0 (z : ℝ) : ℝ := -z^4+(p.k:ℝ)*z^3+(p.b:ℝ)*z^2+(p.d:ℝ)*z
noncomputable def N (v z : ℝ) : ℝ := p.n0 z+v
noncomputable def np (z : ℝ) : ℝ := -4*z^3+3*(p.k:ℝ)*z^2+2*(p.b:ℝ)*z+p.d
noncomputable def B (z : ℝ) : ℝ := 2*(3*z^2+2*(p.g:ℝ)*z)*p.q z+p.P z*(2*z-1-p.e)

def cubic0 : ℚ := -4*p.e*p.d^2
def cubic1 : ℚ := 8*p.a*p.d^2-16*p.e*p.b*p.d
def cubic2 : ℚ := 16*p.g^2*p.e^2-16*p.e*p.b^2-24*p.e*p.k*p.d+32*p.a*p.b*p.d-4*p.d^2
def cubic3 : ℚ := 32*p.e*p.d-48*p.e*p.b*p.k+32*p.a*p.b^2+48*p.a*p.k*p.d-16*p.b*p.d+8*p.g*p.e*(6*p.e-10*p.a*p.g)
noncomputable def cubic (s : ℝ) : ℝ := (p.cubic0:ℝ)+(p.cubic1:ℝ)*s+(p.cubic2:ℝ)*s^2+(p.cubic3:ℝ)*s^3

def cubicQ (s : ℚ) : ℚ := p.cubic0+p.cubic1*s+p.cubic2*s^2+p.cubic3*s^3
noncomputable def constant (s : ℝ) : ℝ := -p.P s*Real.sqrt (p.q s)-p.n0 s
noncomputable def leading (v : ℝ) : ℝ := (p.b:ℝ)^2+2*(p.k:ℝ)*p.d-2*v-(p.g:ℝ)^2*p.e
noncomputable def third (v : ℝ) : ℝ := 2*((p.k:ℝ)*v+(p.b:ℝ)*p.d)
noncomputable def second (v : ℝ) : ℝ := (p.d:ℝ)^2+2*(p.b:ℝ)*v
noncomputable def first (v : ℝ) : ℝ := 2*(p.d:ℝ)*v
noncomputable def xi (s v : ℝ) : ℝ := -(p.third v+2*p.leading v*s)/(2*p.leading v)
noncomputable def etaSq (s v : ℝ) : ℝ :=
  (p.second v+2*p.third v*s+3*p.leading v*s^2)/p.leading v-(p.xi s v)^2
end Parameters

/-- Generic marked algebraic coordinates; row instances only supply rational certificates. -/
structure Coordinates where
  s : ℝ
  v : ℝ
  A : ℝ
  xi : ℝ
  eta : ℝ

noncomputable def coordinates (p : Parameters) (s : ℝ) : Coordinates :=
  let v := p.constant s
  ⟨s,v,p.leading v,p.xi s v,Real.sqrt (p.etaSq s v)⟩

structure Shape (p : Parameters) (v : Coordinates) : Prop where
  factor : ∀ z : ℝ, p.N v.v z ^ 2-p.P z ^ 2*p.q z =
    v.A*(z-v.s)^2*((z-v.xi)^2+v.eta^2)
  A_pos : 0 < v.A
  eta_pos : 0 < v.eta
  s_pos : 0 < v.s
  s_lt : v.s < 1
  negative_branch : p.N v.v v.s = -p.P v.s*Real.sqrt (p.q v.s)

end CatalanCore.Uniform.Decay.Machine.Lowner.Simple
