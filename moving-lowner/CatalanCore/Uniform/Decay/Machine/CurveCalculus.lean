module

public import CatalanCore.Uniform.Decay.Machine.Curve
public import CatalanCore.Uniform.Decay.Machine.Eval.ReducePoly

@[expose] public section

/-!# DF05 restated: calculus of the datum (PERIOD-SPEC §3.1, T1, T3, identity soundness)

The formal derivative is the derivative (T1), the generated real model is the equation (T3), and an
identity checked by normalisation holds pointwise. T2 (the surface chain rule) and the chart-transform
theorems (T3b) stay in `Curve.lean` as statements.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexPolynomial)

section
variable {n : ℕ}

theorem cpolyAt_zero (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (ClosedFormComplexPolynomial.zero : ClosedFormComplexPolynomial n) x z = 0 := by
  simp [cpolyAt, ClosedFormComplexPolynomial.zero, CandidatePolynomial.eval]

theorem eval_smul_map (q : ℚ) (V : CandidateKept n → ℂ) (p : CandidatePolynomial (CandidateKept n)) :
    CandidatePolynomial.eval (Rat.castHom ℂ) V (p.map fun t => ⟨q * t.coeff, t.powers⟩) =
      (q : ℂ) * CandidatePolynomial.eval (Rat.castHom ℂ) V p := by
  induction p with
  | nil => simp [CandidatePolynomial.eval]
  | cons t p ih =>
    simp only [CandidatePolynomial.eval, List.map_cons, List.sum_cons] at ih ⊢
    simp only [CandidatePolynomial.evalMonomial, map_mul]
    rw [ih]
    have e : ∀ r : ℚ, (Rat.castHom ℂ) r = (r : ℂ) := fun _ => rfl
    simp only [e]
    ring

theorem cpolyAt_smulQ (q : ℚ) (p : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (ClosedFormComplexPolynomial.smulQ q p) x z = (q : ℂ) * cpolyAt p x z := by
  unfold cpolyAt ClosedFormComplexPolynomial.smulQ
  simp only [eval_smul_map]
  ring

theorem kept_update (x : Fin n → ℝ) (z w : ℂ) :
    (fun i : CandidateKept n => i.elim w (fun j => (x j : ℂ))) =
      Function.update (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) none w := by
  funext i; cases i <;> simp

theorem hasDerivAt_cpolyAt_z (p : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z : ℂ) :
    HasDerivAt (fun w => cpolyAt p x w) (cpolyAt (ClosedFormComplexPolynomial.pder .z p) x z) z := by
  have hre := Eval.hasDerivAt_evalPoly (σ := CandidateKept n) none
    (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) z p.realCoefficients
  have him := Eval.hasDerivAt_evalPoly (σ := CandidateKept n) none
    (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) z p.imagCoefficients
  have h := hre.add (him.const_mul Complex.I)
  simp only [← kept_update x z] at h
  unfold cpolyAt ClosedFormComplexPolynomial.pder
  exact h

theorem hasDerivAt_cpolyAt_x (p : ClosedFormComplexPolynomial n) (j : Fin n) (x : Fin n → ℝ) (z : ℂ) :
    HasDerivAt (fun r : ℝ => cpolyAt p (Function.update x j r) z)
      (cpolyAt (ClosedFormComplexPolynomial.pder (.x j) p) x z) (x j) := by
  have hre := Eval.hasDerivAt_evalPoly (σ := CandidateKept n) (some j)
    (fun i : CandidateKept n => i.elim z (fun k => (x k : ℂ))) ((x j : ℝ) : ℂ) p.realCoefficients
  have him := Eval.hasDerivAt_evalPoly (σ := CandidateKept n) (some j)
    (fun i : CandidateKept n => i.elim z (fun k => (x k : ℂ))) ((x j : ℝ) : ℂ) p.imagCoefficients
  have h := (hre.add (him.const_mul Complex.I)).comp_ofReal
  have hv : ∀ r : ℝ, Function.update (fun i : CandidateKept n => i.elim z (fun k => (x k : ℂ))) (some j)
      (r : ℂ) = fun i : CandidateKept n => i.elim z (fun k => ((Function.update x j r) k : ℂ)) := by
    intro r; funext i; cases i with
    | none => simp
    | some k => by_cases hk : k = j <;> simp [Function.update_apply, hk]
  have hv0 : Function.update (fun i : CandidateKept n => i.elim z (fun k => (x k : ℂ))) (some j)
      ((x j : ℝ) : ℂ) = fun i : CandidateKept n => i.elim z (fun k => (x k : ℂ)) := by
    funext i; cases i with
    | none => simp
    | some k => by_cases hk : k = j <;> simp [Function.update_apply, hk]
  simp only [Pi.add_apply, hv, hv0, Function.update_eq_self] at h
  unfold cpolyAt ClosedFormComplexPolynomial.pder
  exact h

theorem CurvePoly.hasDerivAt_eval_z (P : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ) :
    HasDerivAt (fun z => P.eval x z y) ((P.pder .z).eval x z y) z := by
  unfold CurvePoly.eval
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (P.deg + 1)) _ =>
    (hasDerivAt_cpolyAt_z (P.coeff k) x z).mul_const (y ^ (k : ℕ)))
  exact this

theorem CurvePoly.hasDerivAt_eval_x (P : CurvePoly n) (j : Fin n) (x : Fin n → ℝ) (z y : ℂ) :
    HasDerivAt (fun r : ℝ => P.eval (Function.update x j r) z y) ((P.pder (.x j)).eval x z y) (x j) := by
  unfold CurvePoly.eval
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (P.deg + 1)) _ =>
    (hasDerivAt_cpolyAt_x (P.coeff k) j x z).mul_const (y ^ (k : ℕ)))
  exact this

theorem CurvePoly.identityZero_eval (P : CurvePoly n) (h : P.identityZero = true)
    (x : Fin n → ℝ) (z y : ℂ) : P.eval x z y = 0 := by
  unfold CurvePoly.eval
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk := List.all_eq_true.mp h k (List.mem_finRange k)
  simp only [ClosedFormComplexPolynomial.isZero, Bool.and_eq_true, List.isEmpty_iff] at hk
  have h1 := CandidatePolynomial.eval_normalize (Rat.castHom ℂ)
    (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) (P.coeff k).realCoefficients
  have h2 := CandidatePolynomial.eval_normalize (Rat.castHom ℂ)
    (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) (P.coeff k).imagCoefficients
  rw [hk.1] at h1; rw [hk.2] at h2
  have e : cpolyAt (P.coeff k) x z = 0 := by
    unfold cpolyAt
    rw [← h1, ← h2]; simp [CandidatePolynomial.eval]
  rw [e, zero_mul]

/-- T1 in `y`. -/
theorem CurvePoly.hasDerivAt_eval_y (P : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ) :
    HasDerivAt (fun y => P.eval x z y) ((P.pder .y).eval x z y) y := by
  set c : ℕ → ℂ := fun k => if h : k < P.deg + 1 then cpolyAt (P.coeff ⟨k, h⟩) x z else 0 with hc
  have hev : ∀ w : ℂ, P.eval x z w = ∑ k ∈ Finset.range (P.deg + 1), c k * w ^ k := by
    intro w
    unfold CurvePoly.eval
    rw [Finset.sum_range (fun k => c k * w ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hc, dif_pos k.isLt]
  have hder : HasDerivAt (fun w => ∑ k ∈ Finset.range (P.deg + 1), c k * w ^ k)
      (∑ k ∈ Finset.range (P.deg + 1), c k * ((k : ℂ) * y ^ (k - 1))) y := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    exact (hasDerivAt_pow k y).const_mul (c k)
  have hfun : (fun w => P.eval x z w) = fun w => ∑ k ∈ Finset.range (P.deg + 1), c k * w ^ k :=
    funext hev
  rw [hfun]
  convert hder using 1
  have hL : (P.pder .y).eval x z y =
      ∑ k ∈ Finset.range (P.deg + 1),
        (if k < P.deg then ((k + 1 : ℕ) : ℂ) * c (k + 1) * y ^ k else 0) := by
    unfold CurvePoly.eval
    rw [Finset.sum_range (fun k => if k < P.deg then ((k + 1 : ℕ) : ℂ) * c (k + 1) * y ^ k else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < P.deg
    · have hk1 : k.val + 1 < P.deg + 1 := by omega
      simp only [CurvePoly.pder, hk, dite_true, ite_true, cpolyAt_smulQ, hc, hk1]
      push_cast
      ring
    · simp [CurvePoly.pder, hk, cpolyAt_zero]
  rw [hL, Finset.sum_range_succ (fun k => if k < P.deg then ((k + 1 : ℕ) : ℂ) * c (k + 1) * y ^ k else 0),
    Finset.sum_range_succ' (fun k => c k * ((k : ℂ) * y ^ (k - 1)))]
  simp only [lt_irrefl, ite_false, add_zero, Nat.cast_zero, zero_mul, mul_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have : k < P.deg := Finset.mem_range.mp hk
  simp only [this, ite_true, Nat.add_sub_cancel]
  push_cast
  ring

theorem CurvePoly.model_holds_iff (P : CurvePoly n) (x : Fin n → ℝ) (y : Fin 4 → ℝ) :
    (∀ e ∈ P.model.equations, CandidatePolynomial.eval (Rat.castHom ℝ) (Sum.elim x y) e = 0) ↔
      P.eval x ⟨y 0, y 1⟩ ⟨y 2, y 3⟩ = 0 := by
  have hval : ∀ L : List (Fin (P.deg + 1)),
      ((L.map fun k => CPair.mul (cpolyZ (P.coeff k)) ((yPair n).pow k.val)).foldr CPair.add
        (⟨[], []⟩ : CPair (Fin n ⊕ Fin 4))).val (Sum.elim x y) =
      (L.map fun k => cpolyAt (P.coeff k) x ⟨y 0, y 1⟩ * (⟨y 2, y 3⟩ : ℂ) ^ (k : ℕ)).sum := by
    intro L
    induction L with
    | nil => apply Complex.ext <;> simp [CPair.val, CandidatePolynomial.eval]
    | cons k L ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      rw [CPair.val_add, CPair.val_mul, CPair.val_pow, val_cpolyZ_at, val_yPair, ih]
      simp
  have htot := hval (List.finRange (P.deg + 1))
  rw [← Fin.sum_univ_def] at htot
  unfold CurvePoly.eval
  rw [← htot, Complex.ext_iff]
  simp only [CurvePoly.model, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    CPair.val, Complex.zero_re, Complex.zero_im]

end

end CatalanCore.Uniform.Decay.Machine
