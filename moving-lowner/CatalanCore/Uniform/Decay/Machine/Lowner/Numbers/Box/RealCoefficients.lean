module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLoop
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryEquations

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists
open SolveAux Complex

def RealAt {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n→ℝ) : Prop := ∀ a∈p,(a.eval x).im=0
 theorem real_zero {n : ℕ} (x : Fin n→ℝ) : ((ComplexScalar.zero : ComplexScalar n).eval x).im=0 := by simp
 theorem real_parameter {n : ℕ} (j : Fin n) (x : Fin n→ℝ) : ((ComplexScalar.parameter j).eval x).im=0 := by
  simp [ComplexScalar.parameter,ComplexScalar.eval,Scalar.eval,Expr.value]
 theorem real_constant {n : ℕ} (q : ℚ) (x : Fin n→ℝ) : ((ComplexScalar.constant q 0 : ComplexScalar n).eval x).im=0 := by simp
 theorem real_neg {n : ℕ} {a : ComplexScalar n} {x : Fin n→ℝ} (ha : (a.eval x).im=0) :
    ((ComplexScalar.neg a).eval x).im=0 := by simp [ha]
 theorem real_add {n : ℕ} {a b : ComplexScalar n} {x : Fin n→ℝ} (ha : (a.eval x).im=0) (hb : (b.eval x).im=0) :
    ((ComplexScalar.add a b).eval x).im=0 := by simp [ha,hb]
 theorem real_mul {n : ℕ} {a b : ComplexScalar n} {x : Fin n→ℝ} (ha : (a.eval x).im=0) (hb : (b.eval x).im=0) :
    ((ComplexScalar.mul a b).eval x).im=0 := by simp [Complex.mul_im,ha,hb]

 theorem RealAt_add {n : ℕ} {p q : CoefficientPolynomial n} {x : Fin n→ℝ}
    (hp : RealAt p x) (hq : RealAt q x) : RealAt (CoefficientPolynomial.add p q) x := by
  induction p generalizing q with
  | nil => exact hq
  | cons a p ih =>
    cases q with
    | nil => exact hp
    | cons b q =>
      intro c hc
      simp only [CoefficientPolynomial.add,List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact real_add (hp a (by simp)) (hq b (by simp))
      · exact ih (fun c hc=>hp c (by simp [hc])) (fun c hc=>hq c (by simp [hc])) c hc

 theorem RealAt_neg {n : ℕ} {p : CoefficientPolynomial n} {x : Fin n→ℝ} (hp : RealAt p x) :
    RealAt (CoefficientPolynomial.neg p) x := by
  intro c hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact real_neg (hp a ha)
 theorem RealAt_sub {n : ℕ} {p q : CoefficientPolynomial n} {x : Fin n→ℝ}
    (hp : RealAt p x) (hq : RealAt q x) : RealAt (CoefficientPolynomial.sub p q) x := RealAt_add hp (RealAt_neg hq)
 theorem RealAt_scale {n : ℕ} {a : ComplexScalar n} {p : CoefficientPolynomial n} {x : Fin n→ℝ}
    (ha : (a.eval x).im=0) (hp : RealAt p x) : RealAt (CoefficientPolynomial.scale a p) x := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  exact real_mul ha (hp b hb)
 theorem RealAt_mul {n : ℕ} {p q : CoefficientPolynomial n} {x : Fin n→ℝ}
    (hp : RealAt p x) (hq : RealAt q x) : RealAt (CoefficientPolynomial.mul p q) x := by
  induction p with
  | nil => intro a ha; simp [CoefficientPolynomial.mul] at ha
  | cons a p ih =>
    apply RealAt_add (RealAt_scale (hp a (by simp)) hq)
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact real_zero x
    · exact ih (fun b hb=>hp b (by simp [hb])) c hc
 theorem RealAt_pow {n : ℕ} {p : CoefficientPolynomial n} {x : Fin n→ℝ} (hp : RealAt p x) (k : ℕ) :
    RealAt (CoefficientPolynomial.pow p k) x := by
  induction k with
  | zero => intro a ha; simp only [CoefficientPolynomial.pow,List.mem_singleton] at ha; subst a; exact real_constant 1 x
  | succ k ih => exact RealAt_mul hp ih
 theorem RealAt_append {n : ℕ} {p q : CoefficientPolynomial n} {x : Fin n→ℝ}
    (hp : RealAt p x) (hq : RealAt q x) : RealAt (p++q) x := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hp a ha
  · exact hq a ha
 theorem RealAt_replicate {n : ℕ} (k : ℕ) (x : Fin n→ℝ) : RealAt (List.replicate k ComplexScalar.zero) x := by
  intro a ha
  have hh : a=ComplexScalar.zero := (List.mem_replicate.mp ha).2
  subst a
  exact real_zero x
 theorem RealAt_getD {n : ℕ} {p : CoefficientPolynomial n} {x : Fin n→ℝ} (hp : RealAt p x) (j : ℕ) :
    ((p.getD j ComplexScalar.zero).eval x).im=0 := by
  by_cases hj : j<p.length
  · rw [List.getD_eq_getElem p ComplexScalar.zero hj]
    exact hp _ (List.getElem_mem hj)
  · rw [List.getD_eq_default p ComplexScalar.zero (by omega)]
    exact real_zero x
 theorem RealAt_set {n : ℕ} {p : CoefficientPolynomial n} {a : ComplexScalar n} {x : Fin n→ℝ}
    (hp : RealAt p x) (ha : (a.eval x).im=0) (j : ℕ) : RealAt (p.set j a) x := by
  induction p generalizing j with
  | nil => intro b hb; simp at hb
  | cons b p ih =>
    cases j with
    | zero =>
      intro c hc
      simp only [List.set_cons_zero,List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ha
      · exact hp c (by simp [hc])
    | succ j =>
      intro c hc
      simp only [List.set_cons_succ,List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hp _ (by simp)
      · exact ih (fun c hc=>hp c (by simp [hc])) j c hc

 theorem RealAt_divisionRun {n : ℕ} (d : CoefficientPolynomial n) (degree : ℕ) (k : ℕ)
    (q r : CoefficientPolynomial n) (x : Fin n→ℝ)
    (hd : RealAt d x) (hq : RealAt q x) (hr : RealAt r x) :
    RealAt (divisionRun d degree k (q,r)).1 x ∧ RealAt (divisionRun d degree k (q,r)).2 x := by
  induction k generalizing q r with
  | zero => exact ⟨hq,hr⟩
  | succ k ih =>
    apply ih
    · exact RealAt_set hq (RealAt_getD hr _) _
    · exact RealAt_sub hr (RealAt_append (RealAt_replicate _ x) (RealAt_scale (RealAt_getD hr _) hd))

 theorem RealAt_divideMonic {n : ℕ} (p d : CoefficientPolynomial n) (degree : ℕ) (x : Fin n→ℝ)
    (hp : RealAt p x) (hd : RealAt d x) :
    RealAt (CoefficientPolynomial.divideMonic p d degree).1 x ∧
      RealAt (CoefficientPolynomial.divideMonic p d degree).2 x := by
  have hh := RealAt_divisionRun d degree (p.length-degree) (List.replicate (p.length-degree) ComplexScalar.zero) p x hd (RealAt_replicate _ x) hp
  rw [divisionRun_eq_fold] at hh
  refine ⟨hh.1,?_⟩
  intro a ha
  exact hh.2 a (List.mem_of_mem_take ha)

#print axioms RealAt_divideMonic
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists

