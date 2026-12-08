module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CoefficientMap

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

/-- Discrete curve data. Flattening order belongs to the format, not to a row-specific proof. -/
structure GeometryFormat where
  heads : List (ℚ×ℕ)
  e : ℚ
  oldBand : Bool
  openedProbe : Bool
  selectedRight : Bool
  halfOrder : ℕ
  halfOrder_pos : 0<halfOrder
  rho : ℚ
  enough : 4+(if oldBand then 1 else 0)≤2+(heads.map Prod.snd).sum

namespace GeometryFormat

def degreeN (f : GeometryFormat) : ℕ := 2+(f.heads.map Prod.snd).sum
def bandBit (f : GeometryFormat) : ℕ := if f.oldBand then 1 else 0
def probeBit (f : GeometryFormat) : ℕ := if f.openedProbe then 1 else 0
def degreeH (f : GeometryFormat) : ℕ := f.degreeN-4-f.bandBit
def freeN (f : GeometryFormat) : ℕ := f.degreeN-3
def oldCount (f : GeometryFormat) : ℕ := if f.oldBand then 2 else 1
def probeCount (f : GeometryFormat) : ℕ := 1+f.probeBit
def unknownCount (f : GeometryFormat) : ℕ := f.freeN+f.degreeH+f.oldCount+f.probeCount+2
def periodCount (f : GeometryFormat) : ℕ := 1+f.probeBit
def flattenOrder (f : GeometryFormat) : ℕ := 2*f.halfOrder
def divisorDegree (f : GeometryFormat) : ℕ := 2*f.degreeN-6
def fullHDegree (f : GeometryFormat) : ℕ := f.degreeH+(if f.openedProbe then 0 else 1)
def simpleHeads (f : GeometryFormat) : List ℚ := (0::f.heads.map Prod.fst).dedup
def kernelDegree (f : GeometryFormat) : ℕ := f.simpleHeads.length+f.bandBit+f.probeBit

def nIndex (f : GeometryFormat) (j : Fin f.freeN) : Fin f.unknownCount :=
  ⟨j.val,by have := j.isLt; unfold unknownCount; omega⟩
def hIndex (f : GeometryFormat) (j : Fin f.degreeH) : Fin f.unknownCount :=
  ⟨f.freeN+j.val,by have := j.isLt; unfold unknownCount; omega⟩
def oldIndex (f : GeometryFormat) (j : Fin f.oldCount) : Fin f.unknownCount :=
  ⟨f.freeN+f.degreeH+j.val,by have := j.isLt; unfold unknownCount; omega⟩
def probeIndex (f : GeometryFormat) (j : Fin f.probeCount) : Fin f.unknownCount :=
  ⟨f.freeN+f.degreeH+f.oldCount+j.val,by have := j.isLt; unfold unknownCount; omega⟩
def xiIndex (f : GeometryFormat) : Fin f.unknownCount :=
  ⟨f.freeN+f.degreeH+f.oldCount+f.probeCount,by unfold unknownCount; omega⟩
def etaIndex (f : GeometryFormat) : Fin f.unknownCount :=
  ⟨f.freeN+f.degreeH+f.oldCount+f.probeCount+1,by unfold unknownCount; omega⟩
def selectedOld (f : GeometryFormat) : Fin f.unknownCount :=
  f.oldIndex ⟨if f.oldBand && f.selectedRight then 1 else 0,by
    unfold oldCount
    cases h : f.oldBand <;> simp [h] <;> split <;> omega⟩
def firstProbe (f : GeometryFormat) : Fin f.unknownCount := f.probeIndex ⟨0,by unfold probeCount; omega⟩

def branchIndices (f : GeometryFormat) : List (Fin f.unknownCount) :=
  (if f.oldBand then (List.finRange f.oldCount).map f.oldIndex else [])++
  (if f.openedProbe then (List.finRange f.probeCount).map f.probeIndex else [])

theorem unknownCount_eq (f : GeometryFormat) :
    f.unknownCount=f.divisorDegree+3+f.probeBit := by
  have hp := f.enough
  unfold unknownCount divisorDegree freeN degreeH oldCount probeCount bandBit probeBit degreeN at *
  cases hb : f.oldBand <;> cases ho : f.openedProbe <;> simp only [hb,ho,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

end GeometryFormat

namespace RationalPolynomial

def add : List ℚ → List ℚ → List ℚ
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::add p q

def scale (a : ℚ) (p : List ℚ) : List ℚ := p.map (a*·)
def sub (p q : List ℚ) : List ℚ := add p (scale (-1) q)
def mul : List ℚ → List ℚ → List ℚ
  | [],_ => []
  | a::p,q => add (scale a q) (0::mul p q)
def pow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | k+1 => mul p (pow p k)
def embed {n : ℕ} (p : List ℚ) : CoefficientPolynomial n := p.map (fun a => ComplexScalar.constant a 0)

end RationalPolynomial

namespace CoefficientPolynomial

def compose {n : ℕ} : CoefficientPolynomial n → CoefficientPolynomial n → CoefficientPolynomial n
  | [],_ => []
  | [a],_ => [a]
  | a::b::p,q => add [a] (mul q (compose (b::p) q))

def indeterminate {n : ℕ} : CoefficientPolynomial n := [ComplexScalar.zero,ComplexScalar.constant 1 0]

def zDerivative {n : ℕ} (p : CoefficientPolynomial n) : CoefficientPolynomial n :=
  (p.drop 1).zipIdx.map (fun (a,j) => ComplexScalar.mul (ComplexScalar.constant (j+1) 0) a)

/-- Finite long division by a monic polynomial of known structural degree. -/
def divideMonic {n : ℕ} (p d : CoefficientPolynomial n) (degree : ℕ) :
    CoefficientPolynomial n × CoefficientPolynomial n :=
  let count := p.length-degree
  let start := (List.replicate count ComplexScalar.zero,p)
  let final := (List.range count).reverse.foldl (fun (q,r) j =>
    let c := r.getD (degree+j) ComplexScalar.zero
    (q.set j c,sub r (List.replicate j ComplexScalar.zero++scale c d))) start
  (final.1,final.2.take degree)

end CoefficientPolynomial

namespace GeometryFormat
open RationalPolynomial

def polePolynomial (f : GeometryFormat) : List ℚ :=
  f.heads.foldl (fun p h => RationalPolynomial.mul p (RationalPolynomial.pow [-h.1,1] h.2)) [0,1]

def topN (f : GeometryFormat) : List ℚ :=
  let p := f.degreeN
  let d := p-1
  let P := f.polePolynomial
  let s0 := -(1+f.e)/2
  let s1 := -(f.e-1)^2/8
  let s2 := -(1+f.e)*(f.e-1)^2/16
  List.ofFn (fun j : Fin (p+1) =>
    if j.val=p then -1 else
    if j.val=p-1 then -(P.getD (d-1) 0+s0) else
    if j.val=p-2 then -(P.getD (d-2) 0+s0*P.getD (d-1) 0+s1) else
    if j.val=p-3 then -(P.getD (d-3) 0+s0*P.getD (d-2) 0+s1*P.getD (d-1) 0+s2) else 0)

def fixedE (f : GeometryFormat) : List ℚ :=
  RationalPolynomial.mul (RationalPolynomial.mul f.polePolynomial f.polePolynomial) [f.e,-(1+f.e),1]

def fixedDelta (f : GeometryFormat) : List ℚ := RationalPolynomial.sub (RationalPolynomial.mul f.topN f.topN) f.fixedE

/-- A finite rational identity of the fixed design; no unknown parameter enters this check. -/
def topMatch (f : GeometryFormat) : Bool :=
  (f.fixedDelta.drop (2*f.degreeN-3)).all (fun a => decide (a=0))

def freePolynomial (f : GeometryFormat) : CoefficientPolynomial f.unknownCount :=
  List.ofFn (fun j : Fin f.freeN => ComplexScalar.parameter (f.nIndex j))

def N (f : GeometryFormat) : CoefficientPolynomial f.unknownCount :=
  CoefficientPolynomial.add (RationalPolynomial.embed f.topN) f.freePolynomial

def H (f : GeometryFormat) : CoefficientPolynomial f.unknownCount :=
  let base := (List.ofFn (fun j : Fin f.degreeH => ComplexScalar.parameter (f.hIndex j)))++[ComplexScalar.constant 1 0]
  if f.openedProbe then base else CoefficientPolynomial.mul
    [ComplexScalar.neg (ComplexScalar.parameter f.firstProbe),ComplexScalar.constant 1 0] base

def realFactor (f : GeometryFormat) : CoefficientPolynomial f.unknownCount :=
  f.branchIndices.foldl (fun p j => CoefficientPolynomial.mul p
    [ComplexScalar.neg (ComplexScalar.parameter j),ComplexScalar.constant 1 0]) [ComplexScalar.constant 1 0]

def divisor (f : GeometryFormat) : CoefficientPolynomial f.unknownCount :=
  CoefficientPolynomial.mul (CoefficientPolynomial.pow f.H 2) f.realFactor

def delta (f : GeometryFormat) : CoefficientPolynomial f.unknownCount :=
  CoefficientPolynomial.add (RationalPolynomial.embed (f.fixedDelta.take (2*f.degreeN-3)))
    (CoefficientPolynomial.add
      (CoefficientPolynomial.scale (ComplexScalar.constant 2 0)
        (CoefficientPolynomial.mul (RationalPolynomial.embed f.topN) f.freePolynomial))
      (CoefficientPolynomial.mul f.freePolynomial f.freePolynomial))

def quotientRemainder (f : GeometryFormat) : CoefficientPolynomial f.unknownCount × CoefficientPolynomial f.unknownCount :=
  CoefficientPolynomial.divideMonic f.delta f.divisor f.divisorDegree

def A (f : GeometryFormat) : ComplexScalar f.unknownCount := f.quotientRemainder.1.getD 2 ComplexScalar.zero

def characteristicRows (f : GeometryFormat) : List (Scalar f.unknownCount) :=
  let Q := f.quotientRemainder.1
  let a := f.A
  let xi := ComplexScalar.parameter f.xiIndex
  let eta := ComplexScalar.parameter f.etaIndex
  (f.quotientRemainder.2.map ComplexScalar.re)++[
    (ComplexScalar.add (Q.getD 1 ComplexScalar.zero) (ComplexScalar.mul (ComplexScalar.constant 2 0) (ComplexScalar.mul a xi))).re,
    (ComplexScalar.sub (Q.getD 0 ComplexScalar.zero)
      (ComplexScalar.mul a (ComplexScalar.add (ComplexScalar.mul xi xi) (ComplexScalar.mul eta eta)))).re]

end GeometryFormat

#print axioms GeometryFormat.unknownCount_eq

end CatalanCore.Uniform.Decay.Machine.SolveAux
