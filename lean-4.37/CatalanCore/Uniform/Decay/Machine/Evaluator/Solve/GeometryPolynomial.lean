module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryFormat

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux.CoefficientPolynomial

/-- Evaluation of the geometric z-polynomial at a complex point. The existing
real argument evaluation remains the coefficient kernel's t evaluation. -/
noncomputable def evalComplex {n : ℕ} : CoefficientPolynomial n → (Fin n → ℝ) → ℂ → ℂ
  | [],_,_ => 0
  | a::p,x,z => a.eval x+z*evalComplex p x z

theorem evalComplex_real {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n → ℝ) (t : ℝ) :
    p.evalComplex x t=p.eval x t := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [evalComplex,eval,ih]

theorem evalComplex_add {n : ℕ} (p q : CoefficientPolynomial n) (x : Fin n → ℝ) (z : ℂ) :
    (add p q).evalComplex x z=evalComplex p x z+q.evalComplex x z := by
  induction p generalizing q with
  | nil => simp [add,evalComplex]
  | cons a p ih => cases q with
    | nil => simp [add,evalComplex]
    | cons b q => simp only [add,evalComplex,ComplexScalar.eval_add,ih]; ring

theorem evalComplex_neg {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n → ℝ) (z : ℂ) :
    (neg p).evalComplex x z= -evalComplex p x z := by
  induction p with
  | nil => simp [neg,evalComplex]
  | cons a p ih =>
    change (ComplexScalar.neg a).eval x+z*(neg p).evalComplex x z= -(a.eval x+z*evalComplex p x z)
    rw [ComplexScalar.eval_neg,ih]
    ring

theorem evalComplex_sub {n : ℕ} (p q : CoefficientPolynomial n) (x : Fin n → ℝ) (z : ℂ) :
    (sub p q).evalComplex x z=evalComplex p x z-q.evalComplex x z := by
  simp only [sub,evalComplex_add,evalComplex_neg,sub_eq_add_neg]

theorem evalComplex_scale {n : ℕ} (a : ComplexScalar n) (p : CoefficientPolynomial n)
    (x : Fin n → ℝ) (z : ℂ) :
    (scale a p).evalComplex x z=a.eval x*evalComplex p x z := by
  induction p with
  | nil => simp [scale,evalComplex]
  | cons b p ih =>
    change (ComplexScalar.mul a b).eval x+z*(scale a p).evalComplex x z=a.eval x*(b.eval x+z*evalComplex p x z)
    rw [ComplexScalar.eval_mul,ih]
    ring

theorem evalComplex_mul {n : ℕ} (p q : CoefficientPolynomial n) (x : Fin n → ℝ) (z : ℂ) :
    (mul p q).evalComplex x z=evalComplex p x z*q.evalComplex x z := by
  induction p with
  | nil => simp [mul,evalComplex]
  | cons a p ih =>
    simp only [mul,evalComplex_add,evalComplex_scale,evalComplex,ComplexScalar.eval_zero,ih]
    ring

theorem evalComplex_pow {n : ℕ} (p : CoefficientPolynomial n) (k : ℕ) (x : Fin n → ℝ) (z : ℂ) :
    (pow p k).evalComplex x z=(evalComplex p x z)^k := by
  induction k with
  | zero => simp [pow,evalComplex]
  | succ k ih => simp only [pow,evalComplex_mul,ih,pow_succ]; ring

theorem evalComplex_compose {n : ℕ} (p q : CoefficientPolynomial n) (x : Fin n → ℝ) (z : ℂ) :
    (compose p q).evalComplex x z=p.evalComplex x (q.evalComplex x z) := by
  induction p with
  | nil => simp [compose,evalComplex]
  | cons a p ih => cases p with
    | nil => simp [compose,evalComplex]
    | cons b p =>
      simp only [compose,evalComplex_add,evalComplex_mul,evalComplex,ih]
      ring

#print axioms evalComplex_compose
end CatalanCore.Uniform.Decay.Machine.SolveAux.CoefficientPolynomial
