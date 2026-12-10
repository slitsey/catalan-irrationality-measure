module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Symbolic
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Params
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Lowner.Integrals

namespace PolynomialCode

def product {n : ℕ} (ps : List (Expression n)) : Expression n :=
  ps.foldr Expression.mul (.constant 1 0)

def term {n : ℕ} (a : Term n) : Expression n :=
  .mul (.mul (.mul (.constant a.a a.b)
    (product (List.ofFn fun k : Fin n => (Expression.parameter k).pow (a.e k))))
    (Expression.position.pow a.i)) (Expression.radical.pow a.j)

def ofTerms {n : ℕ} (p : List (Term n)) : Expression n :=
  p.foldr (fun a s => .add (term a) s) (.constant 0 0)

/-- Exact parameter differentiation before compilation into the evaluator's sparse terms. -/
def parameter {n : ℕ} (k : Fin n) : Expression n → Expression n
  | .constant _ _ => .constant 0 0
  | .parameter i => .constant (if i = k then 1 else 0) 0
  | .position => .constant 0 0
  | .radical => .constant 0 0
  | .add p q => .add (parameter k p) (parameter k q)
  | .mul p q => .add (.mul (parameter k p) q) (.mul p (parameter k q))

def radical {n : ℕ} : Expression n → Expression n
  | .constant _ _ => .constant 0 0
  | .parameter _ => .constant 0 0
  | .position => .constant 0 0
  | .radical => .constant 1 0
  | .add p q => .add (radical p) (radical q)
  | .mul p q => .add (.mul (radical p) q) (.mul p (radical q))

private theorem product_value {n : ℕ} (ps : List (Expression n)) (x : Fin n → ℝ) (t : ℝ) (y : ℂ) :
    (product ps).value x t y = (ps.map fun p => p.value x t y).prod := by
  induction ps with
  | nil => simp [product, Expression.value]
  | cons p ps ih => simpa only [product, List.foldr_cons, Expression.value, List.map_cons, List.prod_cons] using congrArg (p.value x t y * ·) ih

private theorem term_value {n : ℕ} (a : Term n) (x : Fin n → ℝ) (t : ℝ) (y : ℂ) :
    (term a).value x t y = ((a.a : ℂ)+a.b*Complex.I)*(∏ k, (x k : ℂ)^a.e k)*(t : ℂ)^a.i*y^a.j := by
  have hp : (product (List.ofFn fun k : Fin n => (Expression.parameter k).pow (a.e k))).value x t y =
      ∏ k, (x k : ℂ)^a.e k := by
    rw [product_value, List.map_ofFn]
    simp only [Function.comp_def, Expression.value_pow, Expression.value, List.prod_ofFn]
  simp only [term, Expression.value, Expression.value_pow, hp]

/-- Reification preserves every existing CurveIntegral polynomial exactly. -/
theorem ofTerms_value {n : ℕ} (p : List (Term n)) (x : Fin n → ℝ) (t : ℝ) (y : ℂ) :
    (ofTerms p).value x t y = polyVal p x t y := by
  induction p with
  | nil => simp [ofTerms, Expression.value, polyVal]
  | cons a p ih =>
    change (term a).value x t y + (ofTerms p).value x t y = _
    rw [term_value, ih]
    rfl

end PolynomialCode

/-- Automatic parameter derivative of the rational integrand on the same marked curve.
C and s are the certified endpoint bound for the derived integrand. -/
def parameterDerivative {n : ℕ} (A : CurveIntegral n) (k : Fin n) (C s : ℚ) : CurveIntegral n :=
  let P := PolynomialCode.ofTerms A.P
  let N := PolynomialCode.ofTerms A.num
  let D := PolynomialCode.ofTerms A.den
  let Px := PolynomialCode.parameter k P
  let Py := PolynomialCode.radical P
  let Nx := PolynomialCode.parameter k N
  let Ny := PolynomialCode.radical N
  let Dx := PolynomialCode.parameter k D
  let Dy := PolynomialCode.radical D
  { P := A.P
    num := (Expression.sub (.mul (Expression.sub (.mul Nx D) (.mul N Dx)) Py)
      (.mul (Expression.sub (.mul Ny D) (.mul N Dy)) Px)).compile
    den := (Expression.mul (D.pow 2) Py).compile
    y₀ := A.y₀
    C := C
    s := s }

#print axioms PolynomialCode.ofTerms_value

end CatalanCore.Uniform.Decay.Machine.SolveAux

