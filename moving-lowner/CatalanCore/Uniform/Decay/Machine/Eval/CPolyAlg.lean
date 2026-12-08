module

public import CatalanCore.Uniform.Decay.Machine.CurveCalculus

@[expose] public section

/-!# DF05 proof wave, group B: the algebra of `cpolyAt` and the exact point check

`cpolyAt` is additive, multiplicative, commutes with `subst`; hence `P(z0, y0)` as a closed-form polynomial
in the parameters (`CurvePoly.atPointPoly`) evaluates to `P.eval x (cpt x z0) (cpt x y0)`, and its
`isZero` check (an identity in `x`) proves that value is `0` for every `x`. Used by the `.exact`
selector branch of `PlaceSelector.matchDisc` (PERIOD-SPEC §9.6).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexPolynomial ClosedFormComplexExpr ClosedFormScalarExpr)

section
variable {n : ℕ}

/-- A scalar polynomial value as a sum of monomials. -/
theorem ofReal_eval_list (x : Fin n → ℝ) (p : CandidatePolynomial (Fin n)) :
    ((CandidatePolynomial.eval (Rat.castHom ℝ) x p : ℝ) : ℂ) =
      (p.map fun t => ((CandidatePolynomial.evalMonomial (Rat.castHom ℝ) x t : ℝ) : ℂ)).sum := by
  induction p with
  | nil => simp [CandidatePolynomial.eval]
  | cons t p ih =>
    simp only [CandidatePolynomial.eval, List.map_cons, List.sum_cons, Complex.ofReal_add] at ih ⊢
    rw [ih]

theorem ceval_append (V : CandidateKept n → ℂ) (p q : CandidatePolynomial (CandidateKept n)) :
    CandidatePolynomial.eval (Rat.castHom ℂ) V (p ++ q) =
      CandidatePolynomial.eval (Rat.castHom ℂ) V p + CandidatePolynomial.eval (Rat.castHom ℂ) V q := by
  simp [CandidatePolynomial.eval, List.map_append, List.sum_append]

theorem ceval_neg (V : CandidateKept n → ℂ) (p : CandidatePolynomial (CandidateKept n)) :
    CandidatePolynomial.eval (Rat.castHom ℂ) V (CandidatePolynomial.neg p) =
      -CandidatePolynomial.eval (Rat.castHom ℂ) V p := by
  induction p with
  | nil => simp [CandidatePolynomial.eval, CandidatePolynomial.neg]
  | cons t p ih =>
    simp only [CandidatePolynomial.eval, CandidatePolynomial.neg, List.map_cons, List.sum_cons,
      List.map_map] at ih ⊢
    rw [ih]
    simp [CandidatePolynomial.evalMonomial, map_neg, neg_mul]
    ring

theorem cpolyAt_add (p q : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (ClosedFormComplexPolynomial.add p q) x z = cpolyAt p x z + cpolyAt q x z := by
  unfold cpolyAt ClosedFormComplexPolynomial.add
  simp only [ceval_append]
  ring

theorem cpolyAt_mul (p q : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (ClosedFormComplexPolynomial.mul p q) x z = cpolyAt p x z * cpolyAt q x z := by
  unfold cpolyAt ClosedFormComplexPolynomial.mul
  simp only [ceval_append, ceval_neg, CandidatePolynomial.eval_mul]
  linear_combination
    (-(CandidatePolynomial.eval (Rat.castHom ℂ) (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ)))
        p.imagCoefficients *
      CandidatePolynomial.eval (Rat.castHom ℂ) (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ)))
        q.imagCoefficients)) * Complex.I_sq

theorem cpolyAt_one (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (ClosedFormComplexPolynomial.one : ClosedFormComplexPolynomial n) x z = 1 := by
  simp [cpolyAt, ClosedFormComplexPolynomial.one, CandidatePolynomial.eval, CandidatePolynomial.one,
    CandidatePolynomial.evalMonomial]

theorem cpolyAt_pow (p : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z : ℂ) (k : ℕ) :
    cpolyAt (ClosedFormComplexPolynomial.pow p k) x z = cpolyAt p x z ^ k := by
  induction k with
  | zero => simpa [ClosedFormComplexPolynomial.pow] using cpolyAt_one x z
  | succ k ih => rw [ClosedFormComplexPolynomial.pow, cpolyAt_mul, ih, pow_succ]

theorem eval_asConstant (x : Fin n → ℝ) (z : ℂ) (p : CandidatePolynomial (Fin n)) :
    CandidatePolynomial.eval (Rat.castHom ℂ) (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ)))
      (sturmAsConstant p) =
      (p.map fun t => ((CandidatePolynomial.evalMonomial (Rat.castHom ℝ) x t : ℝ) : ℂ)).sum := by
  induction p with
  | nil => simp [CandidatePolynomial.eval, sturmAsConstant]
  | cons t p ih =>
    simp only [sturmAsConstant, CandidatePolynomial.eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    simp [CandidatePolynomial.evalMonomial, Fintype.prod_option]

theorem cpolyAt_ofExpr (e : ClosedFormComplexExpr n) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (ClosedFormComplexPolynomial.ofExpr e) x z = cpt x e := by
  unfold cpolyAt ClosedFormComplexPolynomial.ofExpr
  simp only [eval_asConstant, ← ofReal_eval_list]
  apply Complex.ext <;> simp [cpt, sturmScalarValue]

theorem cpolyAt_monoX (t : CandidateMonomial (CandidateKept n)) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (ClosedFormComplexPolynomial.monoX t) x z =
      (t.coeff : ℂ) * ∏ j : Fin n, (x j : ℂ) ^ (t.powers (some j)) := by
  simp [cpolyAt, ClosedFormComplexPolynomial.monoX, CandidatePolynomial.eval,
    CandidatePolynomial.evalMonomial, Fintype.prod_option]

theorem cpolyAt_foldr_add {ι : Type} (L : List ι) (f : ι → ClosedFormComplexPolynomial n)
    (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt ((L.map f).foldr ClosedFormComplexPolynomial.add ClosedFormComplexPolynomial.zero) x z =
      (L.map fun i => cpolyAt (f i) x z).sum := by
  induction L with
  | nil => simpa using cpolyAt_zero x z
  | cons i L ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [cpolyAt_add, ih]

theorem cpolyAt_subst (a p : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (ClosedFormComplexPolynomial.subst a p) x z = cpolyAt p x (cpolyAt a x z) := by
  have hterm : ∀ (L : List (CandidateMonomial (CandidateKept n))),
      (L.map fun t => cpolyAt (ClosedFormComplexPolynomial.mul (ClosedFormComplexPolynomial.monoX t)
        (ClosedFormComplexPolynomial.pow a (t.powers none))) x z).sum =
      CandidatePolynomial.eval (Rat.castHom ℂ)
        (fun i : CandidateKept n => i.elim (cpolyAt a x z) (fun j => (x j : ℂ))) L := by
    intro L
    unfold CandidatePolynomial.eval
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp, cpolyAt_mul, cpolyAt_monoX, cpolyAt_pow]
    simp [CandidatePolynomial.evalMonomial, Fintype.prod_option]
    ring
  unfold ClosedFormComplexPolynomial.subst
  simp only [cpolyAt_add, cpolyAt_mul]
  rw [cpolyAt_foldr_add, cpolyAt_foldr_add]
  beta_reduce
  rw [hterm, hterm]
  have hI : cpolyAt (⟨[], CandidatePolynomial.one _⟩ : ClosedFormComplexPolynomial n) x z = Complex.I := by
    simp [cpolyAt, CandidatePolynomial.eval, CandidatePolynomial.one, CandidatePolynomial.evalMonomial]
  rw [hI]
  unfold cpolyAt
  ring

end

/-- `P(z0, y0)` as a closed-form polynomial in the parameters. -/
def CurvePoly.atPointPoly {n : ℕ} (P : CurvePoly n) (z0 y0 : ClosedFormComplexExpr n) :
    ClosedFormComplexPolynomial n :=
  (List.finRange (P.deg + 1)).foldl
    (fun acc k => ClosedFormComplexPolynomial.add acc
      (ClosedFormComplexPolynomial.mul
        (ClosedFormComplexPolynomial.subst (ClosedFormComplexPolynomial.ofExpr z0) (P.coeff k))
        (ClosedFormComplexPolynomial.pow (ClosedFormComplexPolynomial.ofExpr y0) k.val)))
    ClosedFormComplexPolynomial.zero

theorem CurvePoly.cpolyAt_atPointPoly {n : ℕ} (P : CurvePoly n) (z0 y0 : ClosedFormComplexExpr n)
    (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (P.atPointPoly z0 y0) x z = P.eval x (cpt x z0) (cpt x y0) := by
  have key : ∀ (L : List (Fin (P.deg + 1))) (acc : ClosedFormComplexPolynomial n),
      cpolyAt (L.foldl (fun acc k => ClosedFormComplexPolynomial.add acc
        (ClosedFormComplexPolynomial.mul
          (ClosedFormComplexPolynomial.subst (ClosedFormComplexPolynomial.ofExpr z0) (P.coeff k))
          (ClosedFormComplexPolynomial.pow (ClosedFormComplexPolynomial.ofExpr y0) k.val))) acc) x z =
      cpolyAt acc x z + (L.map fun k => cpolyAt (P.coeff k) x (cpt x z0) * cpt x y0 ^ (k : ℕ)).sum := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons k L ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, cpolyAt_add, cpolyAt_mul, cpolyAt_subst, cpolyAt_pow, cpolyAt_ofExpr, cpolyAt_ofExpr]
      ring
  unfold CurvePoly.atPointPoly CurvePoly.eval
  rw [key, cpolyAt_zero, zero_add, Fin.sum_univ_def]

theorem cpolyAt_of_isZero {n : ℕ} {p : ClosedFormComplexPolynomial n} (h : p.isZero = true)
    (x : Fin n → ℝ) (z : ℂ) : cpolyAt p x z = 0 := by
  simp only [ClosedFormComplexPolynomial.isZero, Bool.and_eq_true, List.isEmpty_iff] at h
  have h1 := CandidatePolynomial.eval_normalize (Rat.castHom ℂ)
    (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) p.realCoefficients
  have h2 := CandidatePolynomial.eval_normalize (Rat.castHom ℂ)
    (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) p.imagCoefficients
  rw [h.1] at h1; rw [h.2] at h2
  unfold cpolyAt
  rw [← h1, ← h2]; simp [CandidatePolynomial.eval]

/-- The exact identity check `P(z0, y0) ≡ 0` (an identity in the parameters) is sound. -/
theorem CurvePoly.exactRoot_of_check {n : ℕ} (P : CurvePoly n) (z0 y0 : ClosedFormComplexExpr n)
    (h : (P.atPointPoly z0 y0).isZero = true) (x : Fin n → ℝ) :
    P.eval x (cpt x z0) (cpt x y0) = 0 := by
  rw [← CurvePoly.cpolyAt_atPointPoly P z0 y0 x 0]
  exact cpolyAt_of_isZero h x 0

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.cpolyAt_subst
#print axioms CatalanCore.Uniform.Decay.Machine.CurvePoly.exactRoot_of_check
#print axioms CatalanCore.Uniform.Decay.Machine.ofReal_eval_list
#print axioms CatalanCore.Uniform.Decay.Machine.ceval_append
#print axioms CatalanCore.Uniform.Decay.Machine.ceval_neg
#print axioms CatalanCore.Uniform.Decay.Machine.cpolyAt_add
#print axioms CatalanCore.Uniform.Decay.Machine.cpolyAt_mul
#print axioms CatalanCore.Uniform.Decay.Machine.cpolyAt_one
#print axioms CatalanCore.Uniform.Decay.Machine.cpolyAt_pow
#print axioms CatalanCore.Uniform.Decay.Machine.eval_asConstant
#print axioms CatalanCore.Uniform.Decay.Machine.cpolyAt_ofExpr
#print axioms CatalanCore.Uniform.Decay.Machine.cpolyAt_monoX
#print axioms CatalanCore.Uniform.Decay.Machine.cpolyAt_foldr_add
#print axioms CatalanCore.Uniform.Decay.Machine.CurvePoly.cpolyAt_atPointPoly
#print axioms CatalanCore.Uniform.Decay.Machine.cpolyAt_of_isZero
