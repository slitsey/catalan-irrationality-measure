module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Scale
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Kernel

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

/-- A wide packed polynomial, computed from compact inputs. The cap is a coefficient majorant. -/
structure Poly where
  numerator : ℤ×ℤ
  denominator : Powers
  pole : ℕ
  cap : ℕ

def Poly.constant (z : ℤ×ℤ) (den : Powers := ⟨0,0,0,0⟩) : Poly :=
  ⟨z,den,0,z.1.natAbs+z.2.natAbs⟩

def Poly.input (w : ℕ) (p : Kernel.Poly) (den : Powers) : Poly :=
  ⟨p.load w,den,p.pole,p.integerMass⟩

def Poly.neg (p : Poly) : Poly :=
  ⟨(-p.numerator.1,-p.numerator.2),p.denominator,p.pole,p.cap⟩

def Poly.add (bases : Powers) (w : ℕ) (p q : Poly) : Poly :=
  if p.cap=0 then q else if q.cap=0 then p else
  let den := p.denominator.join q.denominator
  let pole := max p.pole q.pole
  let a := (den.sub p.denominator).value bases
  let b := (den.sub q.denominator).value bases
  let ar : ℤ := (a*2^(w*(pole-p.pole)):ℕ)
  let br : ℤ := (b*2^(w*(pole-q.pole)):ℕ)
  ⟨(ar*p.numerator.1+br*q.numerator.1,ar*p.numerator.2+br*q.numerator.2),
    den,pole,a*p.cap+b*q.cap⟩

def Poly.mul (p q : Poly) : Poly :=
  if p.cap=0 ∨ q.cap=0 then Poly.constant (0,0) else
  ⟨Kernel.cmul p.numerator q.numerator,p.denominator.add q.denominator,
    p.pole+q.pole,p.cap*q.cap⟩

def Poly.pow (p : Poly) : ℕ → Poly
  | 0 => Poly.constant (1,0)
  | n+1 => (p.pow n).mul p

/-- The symmetric coordinate (z+1/z)/4 equals s-1/2. -/
def Poly.halfCoordinate (w : ℕ) : Poly :=
  ⟨((2^(2*w)+1:ℕ),0),⟨2,0,0,0⟩,1,2⟩

def Poly.horner (bases : Powers) (w : ℕ) (t : Poly) : List Poly → Poly
  | [] => Poly.constant (0,0)
  | c::cs => c.add bases w (t.mul (Poly.horner bases w t cs))

/-- Horner's evaluation at a node, its first derivative, and the exact second divided difference. -/
def Poly.nodeTaylor (bases : Powers) (w : ℕ) (t node : Poly) : List Poly → Poly×Poly×Poly
  | [] => (Poly.constant (0,0),Poly.constant (0,0),Poly.constant (0,0))
  | c::cs =>
    let old := Poly.nodeTaylor bases w t node cs
    (c.add bases w (node.mul old.1),
      old.1.add bases w (node.mul old.2.1),
      old.2.1.add bases w (t.mul old.2.2))

/-- A final mass is read by binary halving; no packed result or mass is a source literal. -/
def Poly.boundCheck (bases : Powers) (w depth : ℕ) (p : Poly) (num den : ℕ) : Bool :=
  decide (0<den ∧ 2<w ∧ 2*p.pole<2^depth ∧ p.cap<2^(w-2) ∧
    Kernel.signedMass w depth p.numerator*den≤num*p.denominator.value bases)

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
