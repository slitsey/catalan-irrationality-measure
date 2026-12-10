module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Defs
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.ParameterProduct
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Circuit
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Grouping
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Majorants

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

structure RationalTerm where
  numerator : GaussianInt
  denominator : ℕ
  tDegree : ℕ
  yDegree : ℕ
  pointMajorant : ℚ

structure PreparedPolynomial where
  terms : List IntegerTerm
  denominator : ℕ
  tDegree : ℕ
  yDegree : ℕ
  rows : List (List GaussianInt)
  rows_eq : rows=coefficientRows terms
  pointMajorants : List ℚ

/-- This is outside the piece loop. All subsequent coefficient arithmetic is integer. -/
def specializeTerm {n : ℕ} (xd : Fin n → ℚ) (m : Term n) : RationalTerm :=
  let factor := EvaluatorSparse.parameterProduct xd m.e
  let a := m.a * factor
  let b := m.b * factor
  ⟨⟨a.num * b.den, b.num * a.den⟩, a.den*b.den, m.i, m.j,(|m.a|+|m.b|)*|factor|⟩

def specializePolynomial {n : ℕ} (xd : Fin n → ℚ) (p : List (Term n)) : PreparedPolynomial :=
  let raw := p.map (specializeTerm xd)
  let D := (raw.map RationalTerm.denominator).prod
  let terms := raw.map fun m =>
    { coefficient := m.numerator * ((D/m.denominator : ℕ) : GaussianInt)
      tDegree := m.tDegree
      yDegree := m.yDegree : IntegerTerm }
  ⟨terms, D, (terms.map IntegerTerm.tDegree).foldl max 0,
    (terms.map IntegerTerm.yDegree).foldl max 0,coefficientRows terms,rfl,raw.foldr (fun m cs => Guess.addMajorantCoeff m.yDegree m.pointMajorant cs) []⟩

/-- Exact homogenized integer numerator. DT, DY are the polynomial's degree bounds,
so every monomial has the same denominator, including the dyadic scale of Y. -/
def compileNumerator (p : PreparedPolynomial) (tNum yNum : Circuit) (td yd : ℕ) : Circuit :=
  compileDense p.rows tNum yNum td yd

def compiledDenominator (p : PreparedPolynomial) (td yd : ℕ) : ℕ :=
  p.denominator * td^(denseTLength p.rows) * yd^p.rows.length

/-- An integer coefficient list, as a circuit, with its order preserved. -/
def coefficientCircuit : List (ℤ × ℤ) → Circuit
  | [] => .constant 0
  | a :: cs => .add (.constant ⟨a.1,a.2⟩) (.multiply .indeterminate (coefficientCircuit cs))

structure PreparedIntegral (n : ℕ) where
  source : CurveIntegral n
  parameters : Fin n → ℚ
  residual : PreparedPolynomial
  derivative : PreparedPolynomial
  numerator : PreparedPolynomial
  denominator : PreparedPolynomial

def prepareIntegral {n : ℕ} (A : CurveIntegral n) (xd : Fin n → ℚ) : PreparedIntegral n :=
  ⟨A, xd, specializePolynomial xd A.P, specializePolynomial xd (derivY A.P),
    specializePolynomial xd A.num, specializePolynomial xd A.den⟩

end CatalanCore.Uniform.Decay.Machine.Fast.Packing
