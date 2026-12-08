module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteDiskInput
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteShortTime
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteFactorLists
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box Lowner.Numbers.Enclosures.Sheet
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true
namespace FiniteDiskInput

def affineFactor (p : FiniteDiskInput) (bits : ℕ) (a h : ℚ) (r : Disk) : CoefficientData×ℚ :=
  Short.affinePayload bits (Short.beta4 a h) (Short.diskSub p.upper r) p.direction

def shortRadicandFactors (p : FiniteDiskInput) (bits : ℕ) (a h : ℚ) (atRoot : Bool) : List (CoefficientData×ℚ) :=
  [Short.diskPayload bits p.amplitude,Short.diskPayload bits p.direction] ++
    FiniteInput.optional atRoot (Short.diskPayload bits (Short.diskSub p.upper p.endpoint)) ++
    [(Short.tip4 a h).payload bits 0] ++ FiniteInput.optional atRoot ((Short.endpoint4 a h).payload bits 0) ++
    [p.affineFactor bits a h p.lower] ++ p.roots.map (p.affineFactor bits a h)
def shortDenominatorFactors (p : FiniteDiskInput) (bits : ℕ) (a h : ℚ) (atPole : Bool) : List (CoefficientData×ℚ) :=
  [Short.diskPayload bits (rationalDisk 2)] ++
    FiniteInput.optional atPole (Short.diskPayload bits (Short.diskSub p.upper p.endpoint)) ++
    FiniteInput.optional atPole ((Short.endpoint4 a h).payload bits 0) ++ p.poles.map (p.affineFactor bits a h)

theorem Encloses.affineFactor {p : FiniteDiskInput} {g : FiniteFactors} (hp : p.Encloses g)
    (bits : ℕ) (a h : ℚ) (d : Disk) (r : ℂ) (hr : d.Contains r) :
    Ball.Encloses a h (factorPayloadBall (p.affineFactor bits a h d)) (fun t => g.path 4 t-r) := by
  have h0 := Short.diskSub_contains p.upper d _ _ hp.upper hr
  have ht := Short.affinePayload_encloses bits (Short.beta4 a h) (Short.diskSub p.upper d) p.direction
    (upperTip g.ξ g.η-r) ((g.q : ℂ)-upperTip g.ξ g.η) (fun t => (betaTime 4 t : ℂ))
    h0 hp.direction (by simp [Short.beta4])
    (fun t ht u hu he => Short.beta4_eval a h t u (by intro hz; simpa [hz] using hu) he)
  exact Arithmetic.encloses_congr ht (fun t => by simp only [FiniteFactors.path]; ring)

private theorem tip_encloses (bits : ℕ) (a h : ℚ) :
    Ball.Encloses a h (factorPayloadBall ((Short.tip4 a h).payload bits 0)) (fun t => (betaTipFactor 4 t : ℂ)) := by
  apply Short.Polynomial.payload_encloses
  intro t ht u hu he
  rw [Short.tip4_eval a h t u (by intro hz; simpa [hz] using hu) he]
  simp
private theorem endpoint_encloses (bits : ℕ) (a h : ℚ) :
    Ball.Encloses a h (factorPayloadBall ((Short.endpoint4 a h).payload bits 0)) (FiniteFactors.endpointFactor 4) := by
  apply Short.Polynomial.payload_encloses
  intro t ht u hu he
  rw [Short.endpoint4_eval a h t u (by intro hz; simpa [hz] using hu) he]
  simp

private theorem optional_payload {a h : ℚ} (b : Bool) (p : CoefficientData×ℚ) (f : ℝ → ℂ)
    (hp : Ball.Encloses a h (factorPayloadBall p) f) :
    List.Forall₂ (Ball.Encloses a h) ((FiniteInput.optional b p).map factorPayloadBall) (FiniteInput.optional b f) := by
  cases b
  · exact .nil
  · exact .cons hp .nil

private theorem mapped_affine {p : FiniteDiskInput} {g : FiniteFactors} (hp : p.Encloses g)
    (bits : ℕ) (a h : ℚ) (ds : List Disk) (rs : List ℝ)
    (hs : List.Forall₂ (fun d (r : ℝ) => d.Contains (r : ℂ)) ds rs) :
    List.Forall₂ (Ball.Encloses a h) ((ds.map (p.affineFactor bits a h)).map factorPayloadBall)
      (rs.map (fun (r : ℝ) t => g.path 4 t-(r : ℂ))) := by
  induction hs with
  | nil => exact .nil
  | cons hr hs ih => exact .cons (hp.affineFactor bits a h _ _ hr) ih

local infixr:65 " ++₂ " => List.rel_append

theorem Encloses.shortRadicandFactors {p : FiniteDiskInput} {g : FiniteFactors} (hp : p.Encloses g)
    (bits : ℕ) (a h : ℚ) :
    List.Forall₂ (Ball.Encloses a h) ((p.shortRadicandFactors bits a h g.atRoot).map factorPayloadBall)
      (FiniteInput.radicandFunctions g 4) := by
  have he := (List.Forall₂.cons (Short.diskPayload_encloses bits p.amplitude _ hp.amplitude)
      (.cons (Short.diskPayload_encloses bits p.direction _ hp.direction) .nil)) ++₂
    ((optional_payload g.atRoot _ _ (Short.diskPayload_encloses bits _ _ (Short.diskSub_contains _ _ _ _ hp.upper hp.endpoint))) ++₂
      ((List.Forall₂.cons (tip_encloses bits a h) .nil) ++₂
        ((optional_payload g.atRoot _ _ (endpoint_encloses bits a h)) ++₂
          ((List.Forall₂.cons (hp.affineFactor bits a h p.lower _ hp.lower) .nil) ++₂
            mapped_affine hp bits a h p.roots g.roots hp.roots))))
  simpa only [FiniteDiskInput.shortRadicandFactors,FiniteInput.radicandFunctions,List.map_append,List.map_cons,List.map_nil,List.append_assoc] using he

theorem Encloses.shortDenominatorFactors {p : FiniteDiskInput} {g : FiniteFactors} (hp : p.Encloses g)
    (bits : ℕ) (a h : ℚ) :
    List.Forall₂ (Ball.Encloses a h) ((p.shortDenominatorFactors bits a h g.atPole).map factorPayloadBall)
      (FiniteInput.denominatorFunctions g 4) := by
  have hc : Ball.Encloses a h (factorPayloadBall (Short.diskPayload bits (rationalDisk 2))) (fun _ => (2 : ℂ)) := by
    simpa only [Rat.cast_ofNat] using Short.diskPayload_encloses bits (rationalDisk 2) _ (rationalDisk_contains 2)
  have he := (List.Forall₂.cons hc .nil) ++₂
    ((optional_payload g.atPole _ _ (Short.diskPayload_encloses bits _ _ (Short.diskSub_contains _ _ _ _ hp.upper hp.endpoint))) ++₂
      ((optional_payload g.atPole _ _ (endpoint_encloses bits a h)) ++₂
        mapped_affine hp bits a h p.poles g.poles hp.poles))
  simpa only [FiniteDiskInput.shortDenominatorFactors,FiniteInput.denominatorFunctions,List.map_append,List.map_cons,List.map_nil,List.append_assoc] using he
end FiniteDiskInput

/-- Direct short integer arrays, ordered D,S, with no Ball operations/readout. -/
def finiteShortSDFactors (bits : ℕ) (geometry : GeometryFormat) (point : Scalar geometry.unknownCount)
    (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) : List (CoefficientData×ℚ)×List (CoefficientData×ℚ) :=
  let p := finiteDiskInput geometry point lo hi
  (p.shortDenominatorFactors bits a h (FiniteFactory.atPole geometry point),
   p.shortRadicandFactors bits a h (FiniteFactory.atRoot geometry point))

theorem finiteShortSDFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (q : Scalar B.dimension) (j : ℕ) (c : ℚ)
    (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (hc : FiniteFactory.selectionCheck B.geometry q lo hi=true) :
    let ps := finiteShortSDFactors bits B.geometry q lo hi a h
    let I := finiteData (B.family.data x) (q.eval x) j c
    FactorProductEncloses a h (ps.1.map factorPayloadBall) I.denominator ∧
      ∃fs : List (ℝ → ℂ),List.Forall₂ (Ball.Encloses a h) (ps.2.map factorPayloadBall) fs ∧
        ∀t,(fs.map (fun f => f t)).prod=I.radicand t ∧
          ((fs.map (fun f => f t)).map Complex.sqrt).prod=I.radical t := by
  let g := FiniteFactory.model B.geometry q x
  have hp := finiteDiskInput_encloses B.geometry q lo hi x hx
  have he := finiteModel_equivalent B q lo hi x hx hrows ha hheads hc
  refine ⟨⟨FiniteInput.denominatorFunctions g 4,hp.shortDenominatorFactors bits a h,?_⟩,
    ⟨FiniteInput.radicandFunctions g 4,hp.shortRadicandFactors bits a h,?_⟩⟩
  · intro t
    exact (FiniteInput.denominatorFunctions_prod g 4 t).trans (he.denominator 4 t)
  · intro t
    constructor
    · exact (FiniteInput.radicandFunctions_prod g 4 t).trans (he.radicand 4 t)
    · rw [FiniteInput.radicandFunctions_at,FiniteInput.radicalArguments_product]
      exact he.radical 4 t

#print axioms finiteShortSDFactors_encloses
end CatalanCore.Uniform.Decay.Machine.Direct
