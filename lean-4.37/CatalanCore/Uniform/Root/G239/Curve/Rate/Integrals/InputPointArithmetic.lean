module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Kernel

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.Direct

def inputPointInteger (p : Kernel.Poly) : ℤ×ℤ :=
  Kernel.rotate (Kernel.pointRaw p.width p.depth p.packed.1 p.packed.2) ((4-p.pole%4)%4)

def pointPairScale (k : ℤ) (p : ℤ×ℤ) : ℤ×ℤ := (k*p.1,k*p.2)
def pointPairSub (p q : ℤ×ℤ) : ℤ×ℤ := (p.1-q.1,p.2-q.2)
def pointPairMass (p : ℤ×ℤ) : ℕ := p.1.natAbs+p.2.natAbs

def activeNodeLabelCheck (S εden factorDen : ℕ) (factor : ℤ×ℤ) (newFactor : ℤ)
    (oldInput newInput : Kernel.Poly) : Bool :=
  let delta := pointPairSub (Kernel.cmul factor (inputPointInteger newInput))
    (pointPairScale newFactor (inputPointInteger oldInput))
  decide (εden*pointPairMass delta≤2*factorDen*S)

def ordinaryNodeLabelCheck (S εden A B den : ℕ) (W Y : ℤ×ℤ)
    (oldInput newInput : Kernel.Poly) : Bool :=
  let wm := (W.1-(S : ℤ),W.2)
  let total := Kernel.cadd (Kernel.cadd (inputPointInteger oldInput) (inputPointInteger newInput)) (pointPairScale 4 Y)
  let Q := pointPairSub (pointPairScale (A : ℤ) W) (pointPairScale (B : ℤ) wm)
  let N := pointPairSub (pointPairScale (den : ℤ) (Kernel.cmul (Kernel.cmul W wm) total))
    (pointPairScale (2*(S : ℤ)^2) Q)
  decide (0<S ∧ 0<εden ∧ 0<den ∧ (S : ℤ)^2≤W.1^2+W.2^2 ∧
    (S : ℤ)^2≤wm.1^2+wm.2^2 ∧ εden*pointPairMass N≤2*den*S^3)

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
