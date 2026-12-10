module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.CorrectionCheck
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootCheckFacts

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

/-- The six symbolic terms in a correction component, with the original shared root program. -/
def correctionTerms {A : Type*} (o : Operations A) (d : NormalizedData A)
    (v0 v1 v2 v3 w yw U J : A) (transformed : Bool) : List A :=
  let ts := rootTerms o d v0 v1 v2 v3 w yw U J transformed
  let z := o.integer 0
  let A := o.normalize (ts.getD 0 z)
  let V := o.add U (o.neg A)
  let dt := o.normalize (Program.cubicDerivative o w)
  let F := o.mul (if transformed then o.neg (o.mul o.coordinate V)
    else o.add V (o.neg yw)) dt
  [A,ts.getD 1 z,ts.getD 2 z,ts.getD 3 z,ts.getD 4 z,F]

def correctionJets (bases : Powers) (width scale : ℕ) (d : Normalized)
    (params : ParameterJets) (input : RootInput) : List Jet :=
  correctionTerms (Jet.operations 8 bases width scale) (normalizedJets bases scale d)
    params.v0 params.v1 params.v2 params.v3 params.w params.yw
    (Jet.constant 8 bases scale (Poly.input width input.approximation ⟨1,0,0,1⟩))
    (Jet.constant 8 bases scale (Poly.input width input.inverse ⟨1,0,0,1⟩)) input.transformed

 theorem cubicDerivative_relates {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (H : o.Relates v R) {w : A} {z : B} (hw : R w z) :
    R (Program.cubicDerivative o w) (Program.cubicDerivative v z) := by
  dsimp only [Program.cubicDerivative]
  repeat' first
    | exact hw
    | exact H.coordinate
    | apply H.add
    | apply H.mul
    | apply H.neg
    | apply H.pow
    | apply H.integer
    | apply H.constant

 theorem correctionTerms_relates {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (H : o.Relates v R)
    {d : NormalizedData A} {e : NormalizedData B}
    {a0 a1 a2 a3 w yw U J : A} {b0 b1 b2 b3 z zw V K : B} (transformed : Bool)
    (hroot : List.Forall₂ R (rootTerms o d a0 a1 a2 a3 w yw U J transformed)
      (rootTerms v e b0 b1 b2 b3 z zw V K transformed))
    (hw : R w z) (hy : R yw zw) (hU : R U V) :
    List.Forall₂ R (correctionTerms o d a0 a1 a2 a3 w yw U J transformed)
      (correctionTerms v e b0 b1 b2 b3 z zw V K transformed) := by
  have hget (i : ℕ) := H.getD hroot (H.integer 0) i
  have hA := H.normalize (hget 0)
  have hV := H.add hU (H.neg hA)
  have hdt := H.normalize (cubicDerivative_relates H hw)
  have hF : R
      (o.mul (if transformed then o.neg (o.mul o.coordinate (o.add U (o.neg (o.normalize ((rootTerms o d a0 a1 a2 a3 w yw U J transformed).getD 0 (o.integer 0))))))
        else o.add (o.add U (o.neg (o.normalize ((rootTerms o d a0 a1 a2 a3 w yw U J transformed).getD 0 (o.integer 0))))) (o.neg yw)) (o.normalize (Program.cubicDerivative o w)))
      (v.mul (if transformed then v.neg (v.mul v.coordinate (v.add V (v.neg (v.normalize ((rootTerms v e b0 b1 b2 b3 z zw V K transformed).getD 0 (v.integer 0))))))
        else v.add (v.add V (v.neg (v.normalize ((rootTerms v e b0 b1 b2 b3 z zw V K transformed).getD 0 (v.integer 0))))) (v.neg zw)) (v.normalize (Program.cubicDerivative v z))) := by
    cases transformed with
    | false => exact H.mul (H.add hV (H.neg hy)) hdt
    | true => exact H.mul (H.neg (H.mul H.coordinate hV)) hdt
  unfold correctionTerms
  exact List.Forall₂.cons hA (List.Forall₂.cons (hget 1) (List.Forall₂.cons (hget 2)
    (List.Forall₂.cons (hget 3) (List.Forall₂.cons (hget 4)
      (List.Forall₂.cons hF List.Forall₂.nil)))))

#print axioms cubicDerivative_relates
#print axioms correctionTerms_relates
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
