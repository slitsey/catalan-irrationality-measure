module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryPolynomial
public import Mathlib.Algebra.Polynomial.CoeffList

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists
open SolveAux Polynomial

noncomputable def interpret {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n→ℝ) : Polynomial ℂ :=
  ofCoeffList (p.map (fun a=>a.eval x))

 theorem interpret_nil {n : ℕ} (x : Fin n→ℝ) : interpret [] x=0 := by simp [interpret]
 theorem interpret_cons {n : ℕ} (a : ComplexScalar n) (p : CoefficientPolynomial n) (x : Fin n→ℝ) :
    interpret (a::p) x=C (a.eval x)+X*interpret p x := by simp [interpret,ofCoeffList_cons]

 theorem interpret_coeff {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n→ℝ) (j : ℕ) :
    (interpret p x).coeff j=(p.getD j ComplexScalar.zero).eval x := by
  induction p generalizing j with
  | nil => simp [interpret,ComplexScalar.eval_zero]
  | cons a p ih =>
    cases j with
    | zero => simp [interpret,ofCoeffList_cons]
    | succ j => simpa only [interpret_cons,coeff_add,coeff_C,coeff_X_mul,List.getD_cons_succ,Nat.add_one_ne_zero,ite_false,zero_add] using ih j

 theorem interpret_eval {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n→ℝ) (z : ℂ) :
    (interpret p x).eval z=p.evalComplex x z := by
  induction p with
  | nil => simp [interpret,CoefficientPolynomial.evalComplex]
  | cons a p ih => simp only [interpret_cons,eval_add,eval_C,eval_mul,eval_X,ih,CoefficientPolynomial.evalComplex]

 theorem interpret_add {n : ℕ} (p q : CoefficientPolynomial n) (x : Fin n→ℝ) :
    interpret (CoefficientPolynomial.add p q) x=interpret p x+interpret q x := by
  apply Polynomial.funext
  intro z
  simp only [interpret_eval,CoefficientPolynomial.evalComplex_add,eval_add]

 theorem interpret_sub {n : ℕ} (p q : CoefficientPolynomial n) (x : Fin n→ℝ) :
    interpret (CoefficientPolynomial.sub p q) x=interpret p x-interpret q x := by
  apply Polynomial.funext
  intro z
  simp only [interpret_eval,CoefficientPolynomial.evalComplex_sub,eval_sub]

 theorem interpret_scale {n : ℕ} (a : ComplexScalar n) (p : CoefficientPolynomial n) (x : Fin n→ℝ) :
    interpret (CoefficientPolynomial.scale a p) x=C (a.eval x)*interpret p x := by
  apply Polynomial.funext
  intro z
  simp only [interpret_eval,CoefficientPolynomial.evalComplex_scale,eval_mul,eval_C]

 theorem interpret_mul {n : ℕ} (p q : CoefficientPolynomial n) (x : Fin n→ℝ) :
    interpret (CoefficientPolynomial.mul p q) x=interpret p x*interpret q x := by
  apply Polynomial.funext
  intro z
  simp only [interpret_eval,CoefficientPolynomial.evalComplex_mul,eval_mul]

 theorem interpret_replicate {n : ℕ} (k : ℕ) (x : Fin n→ℝ) :
    interpret (List.replicate k ComplexScalar.zero) x=0 := by
  induction k with
  | zero => simp [interpret_nil]
  | succ k ih => simp only [List.replicate_succ,interpret_cons,ComplexScalar.eval_zero,map_zero,ih,mul_zero,add_zero]

 theorem interpret_append {n : ℕ} (p q : CoefficientPolynomial n) (x : Fin n→ℝ) :
    interpret (p++q) x=interpret p x+X^p.length*interpret q x := by
  induction p with
  | nil => simp [interpret_nil]
  | cons a p ih =>
    simp only [List.cons_append,interpret_cons,ih,List.length_cons,pow_succ]
    ring

 theorem interpret_shift {n : ℕ} (k : ℕ) (p : CoefficientPolynomial n) (x : Fin n→ℝ) :
    interpret (List.replicate k ComplexScalar.zero++p) x=X^k*interpret p x := by
  rw [interpret_append,interpret_replicate,List.length_replicate,zero_add]

 theorem interpret_set {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n→ℝ) (j : ℕ) (a : ComplexScalar n)
    (hj : j<p.length) :
    interpret (p.set j a) x=interpret p x+C (a.eval x-(p.getD j ComplexScalar.zero).eval x)*X^j := by
  induction p generalizing j with
  | nil => simp at hj
  | cons b p ih =>
    cases j with
    | zero => simp only [List.set_cons_zero,interpret_cons,List.getD_cons_zero,pow_zero,mul_one]; rw [map_sub]; ring
    | succ j =>
      have hj' : j<p.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj
      simp only [List.set_cons_succ,interpret_cons,ih j hj',List.getD_cons_succ,pow_succ]
      ring

 theorem interpret_coeff_above {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n→ℝ) (j : ℕ) (hj : p.length≤j) :
    (interpret p x).coeff j=0 := by
  rw [interpret_coeff,List.getD_eq_default p ComplexScalar.zero hj,ComplexScalar.eval_zero]

 theorem interpret_take {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n→ℝ) (k : ℕ)
    (h : ∀ j,k≤j → (interpret p x).coeff j=0) : interpret (p.take k) x=interpret p x := by
  apply Polynomial.ext
  intro j
  by_cases hj : j<k
  · simp only [interpret_coeff]
    simp [List.getD_eq_getElem?_getD,hj]
  · rw [interpret_coeff_above _ x j (by simpa only [List.length_take] using (min_le_left k p.length).trans (le_of_not_gt hj)),h j (le_of_not_gt hj)]

#print axioms interpret_set
#print axioms interpret_take
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists

