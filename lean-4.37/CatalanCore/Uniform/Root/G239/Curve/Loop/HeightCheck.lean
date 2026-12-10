module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightArithmetic
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Jet

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

def Program.cubicDerivative {A : Type*} (o : Operations A) (w : A) : A :=
  let x := o.coordinate
  o.add (o.add (o.constant (-16,-11) ⟨1,1,0,0⟩)
    (o.mul (o.integer 2) (o.mul x (o.add (o.mul (o.integer (-4)) w) (o.constant (-9,0) ⟨1,1,0,0⟩)))))
    (o.mul (o.integer 3) (o.mul (o.pow x 2) (o.constant (3,22) ⟨0,1,0,0⟩)))

def Poly.realMassUpper (bases : Powers) (width scale : ℕ) (p : Poly) : ℕ :=
  if p.cap=0 then 0 else
    upperQuotient
      (Kernel.mass width (2^(width-1)) p.readDepth (p.numerator.1+Kernel.offset width p.readDepth).toNat*scale)
      (p.denominator.value bases)

def Jet.realFineBound (bases : Powers) (width scale : ℕ) (p : Jet) : ℕ :=
  p.centre.realMassUpper bases width scale+
    (p.first.map (Poly.massUpper bases width scale)).sum+p.bounds.remainder

/-- Two independent height polynomial inputs are checked directly against the sheet derivatives. -/
def heightDerivativeCheck (bases : Powers) (width scale n : ℕ) (w yw : Jet)
    (u0 u1 u3 q0 q1 : Kernel.Poly) (bound0 bound1 : ℕ) : Bool :=
  let o := Jet.operations 8 bases width scale
  let C := Jet.constant 8 bases scale
  let load := fun p => C (Poly.input width p ⟨1,0,0,1⟩)
  let x := o.coordinate
  let d := Program.cubicDerivative o w
  let D0 := realDerivative width q0
  let D1 := realDerivative width q1
  let F0 := o.add
    (o.mul (o.integer n) (o.mul (o.add (load u0) (o.neg (load u3))) d))
    (o.add (o.mul (o.integer 2) (load q0)) (o.mul x (C D0.1)))
  let F1 := o.add
    (o.mul (o.integer n) (o.mul
      (o.add (o.add (load u1) (o.neg yw)) (o.neg (o.mul x (load u3)))) d))
    (C D1.1)
  u0.valid && u1.valid && u3.valid && q0.valid && q1.valid && D0.2 && D1.2 &&
    decide (q0.packed.2=Kernel.offset q0.width q0.depth ∧ q1.packed.2=Kernel.offset q1.width q1.depth) &&
    F0.fineCheck width && F1.fineCheck width &&
    decide (F0.realFineBound bases width scale≤bound0*scale ∧
      F1.realFineBound bases width scale≤bound1*scale)

def midpointRaw (p : Kernel.Poly) : ℤ×ℤ :=
  Kernel.rotate (Kernel.pointRaw p.width p.depth p.packed.1 p.packed.2) ((4-p.pole%4)%4)

def midpointUpperCheck (scale : ℕ) (p : Kernel.Poly) (num den : ℕ) : Bool :=
  p.valid && decide (0<scale ∧ 0<den ∧ (den:ℤ)*(midpointRaw p).1≤((num*2*scale:ℕ):ℤ))

def complexNodeNormCheck (scale delta : ℕ) (coords : List ℤ) (bound : ℕ) : Bool :=
  decide (coords[6]!.natAbs+coords[7]!.natAbs+10*delta≤bound*scale)

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
