module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryFormat
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.MappedProgram

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

namespace RationalPolynomial

def zDerivative (p : List ℚ) : List ℚ :=
  (p.drop 1).zipIdx.map (fun (a,j) => (j+1)*a)

end RationalPolynomial

namespace Scalar

def promote {n m : ℕ} : Scalar n → Expr n m
  | .const a => .const a
  | .param j => .param j
  | .integral j => Fin.elim0 j
  | .add a b => .add (promote a) (promote b)
  | .mul a b => .mul (promote a) (promote b)
  | .neg a => .neg (promote a)

end Scalar

namespace GeometryFormat

inductive PeriodEndpoint where
  | old
  | probe
  deriving DecidableEq

def endpointIndex (f : GeometryFormat) : PeriodEndpoint → Fin f.unknownCount
  | .old => f.selectedOld
  | .probe => f.firstProbe

def endpointIsBranch (f : GeometryFormat) : PeriodEndpoint → Bool
  | .old => f.oldBand
  | .probe => f.openedProbe

def simplePole (f : GeometryFormat) : List ℚ :=
  f.simpleHeads.foldl (fun p b => RationalPolynomial.mul p [-b,1]) [1]

def multiplicityAt (f : GeometryFormat) (b : ℚ) : ℕ :=
  (if b=0 then 1 else 0)+((f.heads.filter (fun h => decide (h.1=b))).map Prod.snd).sum

/-- P'/D after removing the repeated part D of the pole polynomial P. -/
def logarithmicNumerator (f : GeometryFormat) : List ℚ :=
  f.simpleHeads.foldl (fun out b => RationalPolynomial.add out
    (RationalPolynomial.scale (f.multiplicityAt b)
      ((f.simpleHeads.filter (fun c => decide (c≠b))).foldl (fun p c => RationalPolynomial.mul p [-c,1]) [1]))) []

def nodePolynomial (f : GeometryFormat) : List ℚ := [f.e,-(1+f.e),1]

def rawDifferential (f : GeometryFormat) (N : CoefficientPolynomial f.unknownCount) : CoefficientPolynomial f.unknownCount :=
  let S := RationalPolynomial.embed f.simplePole
  let B := RationalPolynomial.embed f.nodePolynomial
  let C := RationalPolynomial.embed f.logarithmicNumerator
  CoefficientPolynomial.sub
    (CoefficientPolynomial.scale (ComplexScalar.constant 2 0)
      (CoefficientPolynomial.mul (CoefficientPolynomial.mul S B) N.zDerivative))
    (CoefficientPolynomial.mul N
      (CoefficientPolynomial.add
        (CoefficientPolynomial.scale (ComplexScalar.constant 2 0) (CoefficientPolynomial.mul C B))
        (CoefficientPolynomial.mul S B.zDerivative)))

def kernel (f : GeometryFormat) : CoefficientPolynomial f.unknownCount :=
  let raw := (f.rawDifferential f.N).take (f.fullHDegree+f.kernelDegree+1)
  (CoefficientPolynomial.divideMonic raw f.H f.fullHDegree).1.take (f.kernelDegree+1)

/-- The old endpoint is at t=0, where the thin-end coefficients retain relative accuracy. -/
def finitePolynomials (f : GeometryFormat) (endpoint : PeriodEndpoint) :
    CoefficientPolynomial f.unknownCount × CoefficientPolynomial f.unknownCount × CoefficientPolynomial f.unknownCount :=
  let m := f.flattenOrder
  let a : ComplexScalar f.unknownCount := ⟨.param f.xiIndex,.param f.etaIndex⟩
  let abar : ComplexScalar f.unknownCount := ⟨.param f.xiIndex,.neg (.param f.etaIndex)⟩
  let q := ComplexScalar.parameter (f.endpointIndex endpoint)
  let direction := ComplexScalar.sub a q
  let reverseTime : CoefficientPolynomial f.unknownCount :=
    List.replicate m ComplexScalar.zero++[ComplexScalar.constant (m+1) 0,ComplexScalar.constant (-(m : ℚ)) 0]
  let z := CoefficientPolynomial.add [q] (CoefficientPolynomial.scale direction reverseTime)
  let tipFactor := List.ofFn (fun j : Fin m => ComplexScalar.constant (j.val+1) 0)
  let oldFactor := [ComplexScalar.constant (m+1) 0,ComplexScalar.constant (-(m : ℚ)) 0]
  let others := (f.branchIndices.filter (fun j => !(f.endpointIsBranch endpoint && decide (j=f.endpointIndex endpoint)))).foldl
    (fun product j => CoefficientPolynomial.mul product
      (CoefficientPolynomial.sub z [ComplexScalar.parameter j])) [ComplexScalar.constant 1 0]
  let endpointFactor := if f.endpointIsBranch endpoint then CoefficientPolynomial.scale direction oldFactor else [ComplexScalar.constant 1 0]
  let R := CoefficientPolynomial.scale (ComplexScalar.mul f.A (ComplexScalar.sub q a))
    (CoefficientPolynomial.mul tipFactor (CoefficientPolynomial.mul (CoefficientPolynomial.sub z [abar])
      (CoefficientPolynomial.mul endpointFactor others)))
  let exponent := m-1-(if f.endpointIsBranch endpoint then f.halfOrder else 0)
  let monomial := List.replicate exponent ComplexScalar.zero++[ComplexScalar.constant 1 0]
  let B := CoefficientPolynomial.scale
    (ComplexScalar.mul (ComplexScalar.sub q a) (ComplexScalar.constant ((m : ℚ)*(m+1)/2) 0))
    (CoefficientPolynomial.mul (CoefficientPolynomial.sub [q] z)
      (CoefficientPolynomial.mul (CoefficientPolynomial.compose f.kernel z) monomial))
  let D := CoefficientPolynomial.mul (CoefficientPolynomial.compose (RationalPolynomial.embed f.simplePole) z)
    (CoefficientPolynomial.compose (RationalPolynomial.embed f.nodePolynomial) z)
  (R,B,D)

/-- Fixed rational normalizers and amplitudes are numerical settings, not root unknowns. -/
structure IntegralSettings (f : GeometryFormat) where
  normalizer : Fin f.periodCount → ℚ×ℚ
  radicalScale : Fin f.periodCount → ℚ
  denominatorScale : Fin f.periodCount → ℚ
  radicalScale_pos : ∀ j,0<radicalScale j
  denominatorScale_pos : ∀ j,0<denominatorScale j
  integerBoxes : Bool := false
  amplitude : Fin f.periodCount → ℚ
  directionalAmplitude : Fin f.periodCount → Fin f.unknownCount → ℚ
  normalizer_ne : ∀ j,(normalizer j).1≠0 ∨ (normalizer j).2≠0
  amplitude_pos : ∀ j,0<amplitude j
  directionalAmplitude_pos : ∀ j k,0<directionalAmplitude j k

def periodEndpoint (f : GeometryFormat) (j : Fin f.periodCount) : PeriodEndpoint :=
  if j.val=0 then .old else .probe

def slot (f : GeometryFormat) (p : f.IntegralSettings) (j : Fin f.periodCount) : CoefficientSlot f.unknownCount :=
  let (R0,B0,D0) := f.finitePolynomials (f.periodEndpoint j)
  let R := CoefficientPolynomial.scale (ComplexScalar.constant ((p.radicalScale j)^2) 0) R0
  let B := CoefficientPolynomial.scale (ComplexScalar.constant (p.radicalScale j*p.denominatorScale j) 0) B0
  let D := CoefficientPolynomial.scale (ComplexScalar.constant (p.denominatorScale j) 0) D0
  { layout := coefficientLayout R B D
    coefficients := coefficientTuple R B D
    normalizer := p.normalizer j
    amplitude := p.amplitude j
    directionalAmplitude := p.directionalAmplitude j
    normalizer_ne := p.normalizer_ne j
    amplitude_pos := p.amplitude_pos j
    directionalAmplitude_pos := p.directionalAmplitude_pos j
    integerBoxes := p.integerBoxes }

def equationRows (f : GeometryFormat) : List (Expr f.unknownCount f.periodCount) :=
  (f.characteristicRows.map Scalar.promote)++List.ofFn (fun j : Fin f.periodCount =>
    if j.val=0 then Expr.integral j else Expr.add (.integral j) (.const (-f.rho/2)))

/-- One square polynomial/integral system for all four discrete band/probe formats. -/
def system (f : GeometryFormat) (p : f.IntegralSettings) : MappedSystem f.unknownCount f.periodCount where
  slots := f.slot p
  equations := fun i => f.equationRows.getD i.val (.const 0)

def check {f : GeometryFormat} (p : f.IntegralSettings) (lo hi : Fin f.unknownCount → ℚ)
    (A : Matrix (Fin f.unknownCount) (Fin f.unknownCount) ℚ) (settings : MappedSettings f.unknownCount f.periodCount) : Bool :=
  f.topMatch && decide (f.equationRows.length=f.unknownCount) && mappedSolveCheck (f.system p) lo hi A settings

end GeometryFormat

end CatalanCore.Uniform.Decay.Machine.SolveAux
