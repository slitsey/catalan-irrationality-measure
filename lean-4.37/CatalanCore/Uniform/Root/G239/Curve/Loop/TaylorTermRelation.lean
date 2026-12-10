module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.TransformRelation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def rootTaylorTerms {A : Type*} (o : Operations A) (d : NormalizedData A)
    (v0 v1 v2 v3 w yw U : A) (transformed : Bool) : List A :=
  let cs := Program.sourceCoefficients o d v0 v1 v2 v3
  let coeffs := if transformed then Program.transformedCoefficients o cs w yw else Program.regularCoefficients o cs w
  Program.shiftedQuartic o coeffs U

theorem Operations.Relates.rootTaylorTerms {A B : Type*} {o : Operations A} {v : Operations B} {R : A → B → Prop}
    (h : o.Relates v R) {d : NormalizedData A} {e : NormalizedData B}
    {a0 a1 a2 a3 w yw U : A} {b0 b1 b2 b3 z zw V : B}
    (hd1 : R d.a1 e.a1) (hd2 : R d.a2 e.a2) (hd3 : R d.a3 e.a3)
    (hb1 : R d.b1 e.b1) (hb2 : R d.b2 e.b2)
    (h0 : R a0 b0) (h1 : R a1 b1) (h2 : R a2 b2) (h3 : R a3 b3)
    (hw : R w z) (hy : R yw zw) (hU : R U V) (transformed : Bool) :
    List.Forall₂ R (rootTaylorTerms o d a0 a1 a2 a3 w yw U transformed)
      (rootTaylorTerms v e b0 b1 b2 b3 z zw V transformed) := by
  have hcs := h.sourceCoefficients hd1 hd2 hd3 hb1 hb2 h0 h1 h2 h3
  apply h.shiftedQuartic _ hU
  cases transformed with
  | false => exact h.regularCoefficients hcs hw
  | true => exact h.transformedCoefficients hcs hw hy

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
