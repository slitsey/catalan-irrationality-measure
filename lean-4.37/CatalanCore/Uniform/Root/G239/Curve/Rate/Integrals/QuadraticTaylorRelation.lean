module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticRelation
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def quadraticRootTaylorTerms {A : Type*} (o : Operations A) (d : NormalizedData A)
    (v0 v1 v2 v3 a b w yw U : A) (active : Bool) : List A :=
  let cs := Program.sourceCoefficients o d v0 v1 v2 v3
  let coeffs := if active then quadraticTransformed o cs a b w yw else quadraticRegular o cs a b w
  Program.shiftedQuartic o coeffs U

theorem quadraticRootTaylorTerms_relates {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (h : o.Relates v R) {d : NormalizedData A} {e : NormalizedData B}
    {v0 v1 v2 v3 a b w yw U : A} {v0' v1' v2' v3' a' b' w' yw' U' : B}
    (hd1 : R d.a1 e.a1) (hd2 : R d.a2 e.a2) (hd3 : R d.a3 e.a3)
    (hb1 : R d.b1 e.b1) (hb2 : R d.b2 e.b2)
    (h0 : R v0 v0') (h1 : R v1 v1') (h2 : R v2 v2') (h3 : R v3 v3')
    (ha : R a a') (hb : R b b') (hw : R w w') (hy : R yw yw') (hU : R U U') (active : Bool) :
    List.Forall₂ R (quadraticRootTaylorTerms o d v0 v1 v2 v3 a b w yw U active)
      (quadraticRootTaylorTerms v e v0' v1' v2' v3' a' b' w' yw' U' active) := by
  have hcs := h.sourceCoefficients hd1 hd2 hd3 hb1 hb2 h0 h1 h2 h3
  unfold quadraticRootTaylorTerms
  cases active
  · exact h.shiftedQuartic (quadraticRegular_relates h ha hb hw hcs) hU
  · exact h.shiftedQuartic (quadraticTransformed_relates h ha hb hw hy hcs) hU

#print axioms quadraticRootTaylorTerms_relates
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
