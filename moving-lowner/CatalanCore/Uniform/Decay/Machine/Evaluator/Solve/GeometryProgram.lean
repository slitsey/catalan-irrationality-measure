module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryPaths
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.ProgramBuilder

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux
open CoefficientProgram

namespace GeometryFormat
namespace StraightLine
open PolynomialRegisters

abbrev P := PolynomialRegisters

def embed {n : ℕ} (p : List ℚ) : Builder n P := p.mapM (fun q => complexConstant q 0)

structure AlgebraicRegisters (n : ℕ) where
  coordinates : Fin n → Register
  N : P
  H : P
  A : ComplexRegister
  kernel : P

def algebraic (f : GeometryFormat) : Builder f.unknownCount (AlgebraicRegisters f.unknownCount) := do
  let xs ← (List.finRange f.unknownCount).mapM parameter
  let x := fun j : Fin f.unknownCount => xs.getD j.val 0
  let top ← embed f.topN
  let free := List.ofFn (fun j : Fin f.freeN => (x (f.nIndex j),0))
  let N ← add top free
  let base := List.ofFn (fun j : Fin f.degreeH => (x (f.hIndex j),0))++[(1,0)]
  let H ← if f.openedProbe then pure base else do
    let s ← complexNeg (x f.firstProbe,0)
    mul [s,(1,0)] base
  let realFactors ← f.branchIndices.foldlM (fun p j => do
    let s ← complexNeg (x j,0)
    mul p [s,(1,0)]) [(1,0)]
  let divisor ← mul (← pow H 2) realFactors
  let fixed ← embed (f.fixedDelta.take (2*f.degreeN-3))
  let two ← complexConstant 2 0
  let delta ← add fixed (← add (← scale two (← mul top free)) (← mul free free))
  let (Q,_) ← divideMonic delta divisor f.divisorDegree
  let A := Q.getD 2 (0,0)
  let S ← embed f.simplePole
  let B ← embed f.nodePolynomial
  let C ← embed f.logarithmicNumerator
  let raw ← sub (← scale two (← mul (← mul S B) (← zDerivative N)))
    (← mul N (← add (← scale two (← mul C B)) (← mul S (← zDerivative B))))
  let (K,_) ← divideMonic (raw.take (f.fullHDegree+f.kernelDegree+1)) H f.fullHDegree
  pure ⟨x,N,H,A,K.take (f.kernelDegree+1)⟩

def finite (f : GeometryFormat) (d : AlgebraicRegisters f.unknownCount) (endpoint : PeriodEndpoint) :
    Builder f.unknownCount (P×P×P) := do
  let m := f.flattenOrder
  let a : ComplexRegister := (d.coordinates f.xiIndex,d.coordinates f.etaIndex)
  let abar ← complexNeg (0,d.coordinates f.etaIndex)
  let abar ← complexAdd (d.coordinates f.xiIndex,0) abar
  let q : ComplexRegister := (d.coordinates (f.endpointIndex endpoint),0)
  let direction ← complexSub a q
  let ct ← complexConstant (m+1) 0
  let nt ← complexConstant (-(m : ℚ)) 0
  let time := List.replicate m (0,0)++[ct,nt]
  let z ← add [q] (← scale direction time)
  let tip ← (List.finRange m).mapM (fun j => complexConstant (j.val+1) 0)
  let old := [ct,nt]
  let others ← (f.branchIndices.filter (fun j => !(f.endpointIsBranch endpoint && decide (j=f.endpointIndex endpoint)))).foldlM
    (fun product j => do mul product (← sub z [(d.coordinates j,0)])) [(1,0)]
  let atEnd ← if f.endpointIsBranch endpoint then scale direction old else pure [(1,0)]
  let qa ← complexSub q a
  let R ← scale (← complexMul d.A qa) (← mul tip (← mul (← sub z [abar]) (← mul atEnd others)))
  let exponent := m-1-(if f.endpointIsBranch endpoint then f.halfOrder else 0)
  let monomial := List.replicate exponent (0,0)++[(1,0)]
  let jac ← complexConstant ((m : ℚ)*(m+1)/2) 0
  let B ← scale (← complexMul qa jac) (← mul (← sub [q] z) (← mul (← compose d.kernel z) monomial))
  let S ← embed f.simplePole
  let nodes ← embed f.nodePolynomial
  let D ← mul (← compose S z) (← compose nodes z)
  pure (R,B,D)

structure Data (n : ℕ) where
  layout : Lowner.Integrals.Coefficients.Layout
  program : CoefficientProgram n layout.parameterCount

def compile (f : GeometryFormat) (endpoint : PeriodEndpoint) (s d : ℚ) : Data f.unknownCount :=
  let action : Builder f.unknownCount (P×P×P) := do
    let alg ← algebraic f
    let (R,B,D) ← finite f alg endpoint
    let rs ← complexConstant (s^2) 0
    let bs ← complexConstant (s*d) 0
    let ds ← complexConstant d 0
    pure (← scale rs R,← scale bs B,← scale ds D)
  let ((R,B,D),state) := action.run {}
  let L : Lowner.Integrals.Coefficients.Layout := ⟨R.length,B.length,D.length⟩
  let outputs := (R++B++D).flatMap (fun z => [z.1,z.2])
  ⟨L,finish state (fun j => outputs.getD j.val 0)⟩

end StraightLine

def straightSlot (f : GeometryFormat) (p : f.IntegralSettings) (j : Fin f.periodCount) : CoefficientSlot f.unknownCount :=
  let d := StraightLine.compile f (f.periodEndpoint j) (p.radicalScale j) (p.denominatorScale j)
  { layout := d.layout
    coefficients := d.program.expressions
    normalizer := p.normalizer j
    amplitude := p.amplitude j
    directionalAmplitude := p.directionalAmplitude j
    amplitude_pos := p.amplitude_pos j
    directionalAmplitude_pos := p.directionalAmplitude_pos j
    normalizer_ne := p.normalizer_ne j
    integerBoxes := p.integerBoxes
    compiled := some ⟨d.program,rfl⟩ }

/-- Same equation Expr language, with shared straight-line programs in integral slots. -/
def straightSystem (f : GeometryFormat) (p : f.IntegralSettings) : MappedSystem f.unknownCount f.periodCount where
  slots := f.straightSlot p
  equations := fun i => f.equationRows.getD i.val (.const 0)

end GeometryFormat
end CatalanCore.Uniform.Decay.Machine.SolveAux
