module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightCheck
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ProgramRelation
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def heightTerms {A : Type*} (o : Operations A) (n : ℕ)
    (w yw u0 u1 u3 q0 q1 dq0 dq1 : A) : List A :=
  let x := o.coordinate
  let d := Program.cubicDerivative o w
  [o.add (o.mul (o.integer n) (o.mul (o.add u0 (o.neg u3)) d))
      (o.add (o.mul (o.integer 2) q0) (o.mul x dq0)),
    o.add (o.mul (o.integer n) (o.mul
      (o.add (o.add u1 (o.neg yw)) (o.neg (o.mul x u3))) d)) dq1]

namespace Operations.Relates
variable {A B : Type*} {o : Operations A} {v : Operations B} {R : A → B → Prop}
variable (h : o.Relates v R)
include h

theorem cubicDerivative {w : A} {z : B} (hw : R w z) :
    R (Program.cubicDerivative o w) (Program.cubicDerivative v z) := by
  unfold Program.cubicDerivative
  repeat' first
    | assumption
    | apply h.add
    | apply h.mul
    | apply h.integer
    | apply h.constant
    | apply h.coordinate
    | apply h.pow

theorem heightTerms (n : ℕ) {w yw u0 u1 u3 q0 q1 dq0 dq1 : A}
    {z zw v0 v1 v3 r0 r1 dr0 dr1 : B}
    (hw : R w z) (hy : R yw zw) (h0 : R u0 v0) (h1 : R u1 v1) (h3 : R u3 v3)
    (hq0 : R q0 r0) (hq1 : R q1 r1) (hd0 : R dq0 dr0) (hd1 : R dq1 dr1) :
    List.Forall₂ R (Compact.heightTerms o n w yw u0 u1 u3 q0 q1 dq0 dq1)
      (Compact.heightTerms v n z zw v0 v1 v3 r0 r1 dr0 dr1) := by
  have hder := h.cubicDerivative hw
  unfold Compact.heightTerms
  repeat' first
    | assumption
    | exact List.Forall₂.nil
    | apply List.Forall₂.cons
    | apply h.add
    | apply h.mul
    | apply h.neg
    | apply h.integer
    | apply h.coordinate

end Operations.Relates
#print axioms Operations.Relates.heightTerms
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
