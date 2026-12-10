module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.TransformRelation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def rootTerms {A : Type*} (o : Operations A) (d : NormalizedData A)
    (v0 v1 v2 v3 w yw U J : A) (transformed : Bool) : List A :=
  let cs := Program.sourceCoefficients o d v0 v1 v2 v3
  let coeffs := if transformed then Program.transformedCoefficients o cs w yw else Program.regularCoefficients o cs w
  let shifted := Program.shiftedQuartic o coeffs U
  let z := o.integer 0
  [o.mul J (shifted.getD 0 z),o.add (o.integer 1) (o.neg (o.mul J (shifted.getD 1 z))),
    o.mul J (shifted.getD 2 z),o.mul J (shifted.getD 3 z),o.mul J (shifted.getD 4 z)]

namespace Operations.Relates
variable {A B : Type*} {o : Operations A} {v : Operations B} {R : A → B → Prop}

theorem rootTerms (h : o.Relates v R) {d : NormalizedData A} {e : NormalizedData B}
    {a0 a1 a2 a3 w yw U J : A} {b0 b1 b2 b3 z zw V K : B}
    (hd1 : R d.a1 e.a1) (hd2 : R d.a2 e.a2) (hd3 : R d.a3 e.a3)
    (hb1 : R d.b1 e.b1) (hb2 : R d.b2 e.b2)
    (h0 : R a0 b0) (h1 : R a1 b1) (h2 : R a2 b2) (h3 : R a3 b3)
    (hw : R w z) (hy : R yw zw) (hU : R U V) (hJ : R J K) (transformed : Bool) :
    List.Forall₂ R (Compact.rootTerms o d a0 a1 a2 a3 w yw U J transformed)
      (Compact.rootTerms v e b0 b1 b2 b3 z zw V K transformed) := by
  have hcs := h.sourceCoefficients hd1 hd2 hd3 hb1 hb2 h0 h1 h2 h3
  have hcoeffs : List.Forall₂ R
      (if transformed then Program.transformedCoefficients o (Program.sourceCoefficients o d a0 a1 a2 a3) w yw
        else Program.regularCoefficients o (Program.sourceCoefficients o d a0 a1 a2 a3) w)
      (if transformed then Program.transformedCoefficients v (Program.sourceCoefficients v e b0 b1 b2 b3) z zw
        else Program.regularCoefficients v (Program.sourceCoefficients v e b0 b1 b2 b3) z) := by
    cases transformed with
    | false => exact h.regularCoefficients hcs hw
    | true => exact h.transformedCoefficients hcs hw hy
  have hshift := h.shiftedQuartic hcoeffs hU
  have hget (i : ℕ) := h.getD hshift (h.integer 0) i
  unfold Compact.rootTerms
  repeat' first
    | assumption
    | exact List.Forall₂.nil
    | apply List.Forall₂.cons
    | apply hget
    | apply h.mul
    | apply h.add
    | apply h.neg
    | apply h.integer

end Operations.Relates
#print axioms Operations.Relates.rootTerms
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
