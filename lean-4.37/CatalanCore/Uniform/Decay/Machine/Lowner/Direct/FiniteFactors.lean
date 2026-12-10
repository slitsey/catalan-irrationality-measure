module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteFactorLists
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteFactorySound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FactorPayload
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

def finiteBallFactors (bits : ℕ) (geometry : GeometryFormat) (point : Scalar geometry.unknownCount)
    (j : ℕ) (c : ℚ) (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) : List Ball×List Ball×List Ball :=
  let A := packedArithmetic bits
  let p := finiteInput bits geometry point lo hi
  let t := A.time a h
  let root := FiniteFactory.atRoot geometry point
  let pole := FiniteFactory.atPole geometry point
  let exponent := (4-1)+4*j-(4*(if pole then 1 else 0)+2*(if root then 1 else 0))
  let kernel := A.kernelAt geometry lo hi (p.path A 4 t)
  (p.momentFactors A 2 j exponent (A.rational c) t kernel,
    p.denominatorFactors A pole 4 t,p.radicandFactors A root 4 t)

def finiteFactors (bits : ℕ) (geometry : GeometryFormat) (point : Scalar geometry.unknownCount)
    (j : ℕ) (c : ℚ) (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) :
    List (CoefficientData×ℚ)×List (CoefficientData×ℚ)×List (CoefficientData×ℚ) :=
  let ps := finiteBallFactors bits geometry point j c lo hi a h
  (ballFactorPayloads ps.1,ballFactorPayloads ps.2.1,ballFactorPayloads ps.2.2)

def finiteLeafFactors (bits : ℕ) (geometry : GeometryFormat) (leaf : ValueLeaf geometry.unknownCount)
    (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) :
    List (CoefficientData×ℚ)×List (CoefficientData×ℚ)×List (CoefficientData×ℚ) :=
  match leaf with
  | .reW q | .imW q => finiteFactors bits geometry q 1 1 lo hi a h
  | .V q => finiteFactors bits geometry q 2 (1/2) lo hi a h
  | _ => ([],[],[])

theorem finiteBallFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (q : Scalar B.dimension) (j : ℕ) (c : ℚ)
    (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (hc : FiniteFactory.selectionCheck B.geometry q lo hi=true) :
    let ps := finiteBallFactors bits B.geometry q j c lo hi a h
    let I := finiteData (B.family.data x) (q.eval x) j c
    FactorProductEncloses a h ps.1 I.numerator ∧ FactorProductEncloses a h ps.2.1 I.denominator ∧
      FactorProductEncloses a h ps.2.2 I.radicand := by
  let A := packedArithmetic bits
  have H : A.Sound := packedArithmetic_sound bits
  let p := finiteInput bits B.geometry q lo hi
  let g := FiniteFactory.model B.geometry q x
  let K := (canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)
  let t := A.time a h
  have ht : Ball.Encloses a h t (fun s => (s : ℂ)) := H.time a h
  have hp : p.Encloses a h g := finiteInput_encloses bits B.geometry q lo hi x hx a h
  have he := finiteModel_equivalent B q lo hi x hx hrows ha hheads hc
  have hk : Ball.Encloses a h (A.kernelAt B.geometry lo hi (p.path A 4 t))
      (fun s => K.eval (g.path 4 s)) :=
    H.kernelAt B lo hi x a h hx hrows ha hheads (p.path A 4 t) (g.path 4) (hp.path H ht 4)
  have hN := hp.momentFactors H ht 2 j (c : ℂ) K (H.rational a h c) hk
  have hD := hp.denominatorFactors H ht 4
  have hS := hp.radicandFactors H ht 4
  refine ⟨⟨FiniteInput.momentFunctions g 2 j c K,hN,?_⟩,
    ⟨FiniteInput.denominatorFunctions g 4,hD,?_⟩,⟨FiniteInput.radicandFunctions g 4,hS,?_⟩⟩
  · intro s
    exact (FiniteInput.momentFunctions_prod g 2 j c K s).trans (he.momentNumerator 2 j c K s)
  · intro s
    exact (FiniteInput.denominatorFunctions_prod g 4 s).trans (he.denominator 4 s)
  · intro s
    exact (FiniteInput.radicandFunctions_prod g 4 s).trans (he.radicand 4 s)

theorem finiteFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (q : Scalar B.dimension) (j : ℕ) (c : ℚ)
    (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (hc : FiniteFactory.selectionCheck B.geometry q lo hi=true) :
    let ps := finiteFactors bits B.geometry q j c lo hi a h
    let I := finiteData (B.family.data x) (q.eval x) j c
    FactorProductEncloses a h (ps.1.map factorPayloadBall) I.numerator ∧
      FactorProductEncloses a h (ps.2.1.map factorPayloadBall) I.denominator ∧
      FactorProductEncloses a h (ps.2.2.map factorPayloadBall) I.radicand := by
  have hp := finiteBallFactors_encloses bits B q j c lo hi x a h hx hrows ha hheads hc
  exact ⟨factorPayloads_enclose hp.1,factorPayloads_enclose hp.2.1,factorPayloads_enclose hp.2.2⟩

theorem finiteLeafFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (leaf : ValueLeaf B.dimension)
    (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (hc : finiteLeafCheck B.geometry leaf lo hi=true) :
    let ps := finiteLeafFactors bits B.geometry leaf lo hi a h
    let I := leafData leaf (B.family.data x) x
    FactorProductEncloses a h (ps.1.map factorPayloadBall) I.numerator ∧
      FactorProductEncloses a h (ps.2.1.map factorPayloadBall) I.denominator ∧
      FactorProductEncloses a h (ps.2.2.map factorPayloadBall) I.radicand := by
  cases leaf with
  | reW q =>
    simpa only [finiteLeafFactors,leafData,Rat.cast_one] using
      finiteFactors_encloses bits B q 1 1 lo hi x a h hx hrows ha hheads hc
  | imW q =>
    simpa only [finiteLeafFactors,leafData,Rat.cast_one] using
      finiteFactors_encloses bits B q 1 1 lo hi x a h hx hrows ha hheads hc
  | V q =>
    simpa only [finiteLeafFactors,leafData,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      finiteFactors_encloses bits B q 2 (1/2) lo hi x a h hx hrows ha hheads hc
  | rePhaseInf => contradiction
  | imPhaseInf => contradiction
  | L => contradiction

#print axioms finiteLeafFactors_encloses
#print axioms finiteBallFactors_encloses
#print axioms finiteFactors_encloses
end CatalanCore.Uniform.Decay.Machine.Direct
