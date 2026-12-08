module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Arithmetic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Homogeneous
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Arithmetic
open SolveAux Lowner.Integrals Lowner.Numbers.Box.DivisionLists Polynomial
open scoped BigOperators

theorem encloses_map {a h : ℚ} {ι : Type} (js : List ι) (p : ι → Ball) (f : ι → ℝ → ℂ)
    (hf : ∀j,Ball.Encloses a h (p j) (f j)) :
    List.Forall₂ (Ball.Encloses a h) (js.map p) (js.map f) := by
  induction js with
  | nil => exact .nil
  | cons j js ih => exact .cons (hf j) ih

theorem list_sum_range (k : ℕ) (f : ℕ → Polynomial ℂ) :
    ((List.range k).map f).sum=∑i∈Finset.range k,f i := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,ih,Finset.sum_range_succ]

theorem complex_sum_range (k : ℕ) (f : ℕ → ℂ) :
    ((List.range k).map f).sum=∑i∈Finset.range k,f i := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,ih,Finset.sum_range_succ]

def homogeneous {n : ℕ} (A : Arithmetic) (parameters : Fin n → Ball) (z d : Ball)
    (p : CoefficientPolynomial n) (degree : ℕ) : Ball :=
  A.sum ((List.range (degree+1)).map (fun j =>
    A.mul (A.mul (A.complex parameters (p.getD j ComplexScalar.zero)) (A.pow z j)) (A.pow d (degree-j))))

theorem Sound.homogeneous {n : ℕ} {A : Arithmetic} (H : A.Sound) (parameters : Fin n → Ball)
    (x : Fin n → ℝ) (a h : ℚ) (hx : ∀j,Ball.Encloses a h (parameters j) (fun _ => (x j : ℂ)))
    (z d : Ball) (Z D : ℝ → ℂ) (hz : Ball.Encloses a h z Z) (hd : Ball.Encloses a h d D)
    (p : CoefficientPolynomial n) (degree : ℕ) :
    Ball.Encloses a h (A.homogeneous parameters z d p degree)
      (fun t => (homogeneousAlong (interpret p x) degree
        (Polynomial.C (Z t)) (Polynomial.C (D t))).eval (0 : ℂ)) := by
  have hc (j : ℕ) : Ball.Encloses a h (A.complex parameters (p.getD j ComplexScalar.zero))
      (fun _ => (interpret p x).coeff j) := by
    simpa only [interpret_coeff] using H.complex parameters x a h hx (p.getD j ComplexScalar.zero)
  have hs := H.sum (encloses_map (List.range (degree+1))
    (fun j => A.mul (A.mul (A.complex parameters (p.getD j ComplexScalar.zero)) (A.pow z j)) (A.pow d (degree-j)))
    (fun j t => (interpret p x).coeff j*(Z t)^j*(D t)^(degree-j))
    (fun j => H.mul a h _ _ _ _ (H.mul a h _ _ _ _ (hc j) (H.pow hz j)) (H.pow hd (degree-j))))
  exact encloses_congr hs (fun t => by
    simp only [List.map_map,Function.comp_def,complex_sum_range,homogeneousAlong_eval,Polynomial.eval_C])

/-- The same direct homogenization, expressed at the actual compactified
polynomial values rather than a coefficient-vector interface. -/
theorem Sound.homogeneous_polynomials {n : ℕ} {A : Arithmetic} (H : A.Sound) (parameters : Fin n → Ball)
    (x : Fin n → ℝ) (a h : ℚ) (hx : ∀j,Ball.Encloses a h (parameters j) (fun _ => (x j : ℂ)))
    (z d : Ball) (Z D : Polynomial ℂ)
    (hz : Ball.Encloses a h z (fun t => Z.eval (t : ℂ)))
    (hd : Ball.Encloses a h d (fun t => D.eval (t : ℂ)))
    (p : CoefficientPolynomial n) (degree : ℕ) :
    Ball.Encloses a h (A.homogeneous parameters z d p degree)
      (fun t => (homogeneousAlong (interpret p x) degree Z D).eval (t : ℂ)) := by
  exact encloses_congr (H.homogeneous parameters x a h hx z d _ _ hz hd p degree)
    (fun t => by simp only [homogeneousAlong_eval,Polynomial.eval_C])

#print axioms Sound.homogeneous
#print axioms Sound.homogeneous_polynomials
end CatalanCore.Uniform.Decay.Machine.Direct.Arithmetic
