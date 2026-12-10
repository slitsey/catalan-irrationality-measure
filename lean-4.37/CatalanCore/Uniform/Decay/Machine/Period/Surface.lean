module

public import CatalanCore.Uniform.Decay.Machine.Eval.CPolyAlg
public import CatalanCore.Uniform.Decay.Machine.Period.LiftAux

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 proof wave, group A: the algebra of `CurvePoly.eval` and the surface chain rule (T2)

`eval` is additive and multiplicative (through the coefficient function `cval` and `polyAt`), and the
composite `z' ↦ Q(z', Y z')` has the derivative `Q_z + Q_y Y'`. With `P(z', Y z') ≡ 0` this gives the
formula of `CurveFun.surfaceDeriv`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexPolynomial)
open Filter Topology

section
variable {n : ℕ}

theorem CurvePoly.cval_eq_coeffAt (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) (k : ℕ) :
    P.cval x z k = cpolyAt (P.coeffAt k) x z := by
  unfold CurvePoly.cval CurvePoly.coeffAt
  split_ifs with h
  · rfl
  · exact (cpolyAt_zero x z).symm

theorem CurvePoly.cval_of_ge (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) {k : ℕ}
    (hk : P.deg + 1 ≤ k) : P.cval x z k = 0 := by
  unfold CurvePoly.cval
  rw [dif_neg (by omega)]

theorem cpolyAt_neg (p : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (ClosedFormComplexPolynomial.neg p) x z = -cpolyAt p x z := by
  unfold cpolyAt ClosedFormComplexPolynomial.neg
  simp only [ceval_neg]
  ring

theorem CurvePoly.polyAt_coeff' (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) (m : ℕ) :
    (P.polyAt x z).coeff m = P.cval x z m := by
  rw [P.polyAt_coeff]; rfl

theorem CurvePoly.cval_add (P Q : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) (k : ℕ) :
    (CurvePoly.add P Q).cval x z k = P.cval x z k + Q.cval x z k := by
  rw [cval_eq_coeffAt, cval_eq_coeffAt, cval_eq_coeffAt]
  by_cases h : k < (CurvePoly.add P Q).deg + 1
  · have : (CurvePoly.add P Q).coeffAt k =
        ClosedFormComplexPolynomial.add (P.coeffAt k) (Q.coeffAt k) := by
      unfold CurvePoly.coeffAt; rw [dif_pos h]; rfl
    rw [this, cpolyAt_add]
  · have h1 : ¬ k < P.deg + 1 := fun h' => h (by show k < max P.deg Q.deg + 1; omega)
    have h2 : ¬ k < Q.deg + 1 := fun h' => h (by show k < max P.deg Q.deg + 1; omega)
    unfold CurvePoly.coeffAt
    rw [dif_neg h, dif_neg h1, dif_neg h2]
    simp [cpolyAt_zero]

theorem CurvePoly.cval_neg (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) (k : ℕ) :
    (CurvePoly.neg P).cval x z k = -P.cval x z k := by
  unfold CurvePoly.cval
  by_cases h : k < P.deg + 1
  · have h' : k < P.neg.deg + 1 := h
    rw [dif_pos h, dif_pos h']
    exact cpolyAt_neg _ x z
  · have h' : ¬ k < P.neg.deg + 1 := h
    rw [dif_neg h, dif_neg h']; simp

theorem CurvePoly.cval_mul (P Q : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) (m : ℕ) :
    (CurvePoly.mul P Q).cval x z m =
      ∑ i ∈ Finset.range (m + 1), P.cval x z i * Q.cval x z (m - i) := by
  by_cases h : m < (CurvePoly.mul P Q).deg + 1
  · rw [cval_eq_coeffAt]
    unfold CurvePoly.coeffAt
    rw [dif_pos h]
    show cpolyAt (((List.range (m + 1)).map fun i =>
      ClosedFormComplexPolynomial.mul (P.coeffAt i) (Q.coeffAt (m - i))).foldr
        ClosedFormComplexPolynomial.add ClosedFormComplexPolynomial.zero) x z = _
    rw [cpolyAt_foldr_add]
    have : ∀ f : ℕ → ℂ, ((List.range (m + 1)).map f).sum = ∑ i ∈ Finset.range (m + 1), f i :=
      fun f => by first | rfl | simp [Finset.sum_range]
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cpolyAt_mul, ← cval_eq_coeffAt, ← cval_eq_coeffAt]
  · rw [cval_of_ge _ x z (by omega)]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hh : P.deg + Q.deg + 1 ≤ m := by
      by_contra hc; exact h (by show m < P.deg + Q.deg + 1; omega)
    by_cases hP : i ≤ P.deg
    · rw [Q.cval_of_ge x z (by omega), mul_zero]
    · rw [P.cval_of_ge x z (by omega), zero_mul]

theorem CurvePoly.polyAt_add (P Q : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) :
    (CurvePoly.add P Q).polyAt x z = P.polyAt x z + Q.polyAt x z :=
  Polynomial.ext fun m => by
    rw [Polynomial.coeff_add, polyAt_coeff', polyAt_coeff', polyAt_coeff', cval_add]

theorem CurvePoly.polyAt_neg (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) :
    (CurvePoly.neg P).polyAt x z = -P.polyAt x z :=
  Polynomial.ext fun m => by
    rw [Polynomial.coeff_neg, polyAt_coeff', polyAt_coeff', cval_neg]

theorem CurvePoly.polyAt_mul (P Q : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) :
    (CurvePoly.mul P Q).polyAt x z = P.polyAt x z * Q.polyAt x z :=
  Polynomial.ext fun m => by
    rw [Polynomial.coeff_mul, polyAt_coeff', cval_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [polyAt_coeff']

theorem CurvePoly.eval_add (P Q : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ) :
    (P + Q).eval x z y = P.eval x z y + Q.eval x z y := by
  rw [← eval_polyAt, ← eval_polyAt, ← eval_polyAt]
  show ((CurvePoly.add P Q).polyAt x z).eval y = _
  rw [polyAt_add, Polynomial.eval_add]

theorem CurvePoly.eval_neg (P : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ) :
    (CurvePoly.neg P).eval x z y = -P.eval x z y := by
  rw [← eval_polyAt, ← eval_polyAt, polyAt_neg, Polynomial.eval_neg]

theorem CurvePoly.eval_sub (P Q : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ) :
    (P - Q).eval x z y = P.eval x z y - Q.eval x z y := by
  show (CurvePoly.add P (CurvePoly.neg Q)).eval x z y = _
  have := CurvePoly.eval_add P (CurvePoly.neg Q) x z y
  rw [show (P + CurvePoly.neg Q) = CurvePoly.add P (CurvePoly.neg Q) from rfl] at this
  rw [this, eval_neg, sub_eq_add_neg]

theorem CurvePoly.eval_mul (P Q : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ) :
    (P * Q).eval x z y = P.eval x z y * Q.eval x z y := by
  rw [← eval_polyAt, ← eval_polyAt, ← eval_polyAt]
  show ((CurvePoly.mul P Q).polyAt x z).eval y = _
  rw [polyAt_mul, Polynomial.eval_mul]

/-! ### The `y`-derivative as a sum, and the composite derivative -/

theorem CurvePoly.eval_pder_y_fin (Q : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ) :
    (Q.pder .y).eval x z y =
      ∑ k : Fin (Q.deg + 1), cpolyAt (Q.coeff k) x z * (((k : ℕ) : ℂ) * y ^ ((k : ℕ) - 1)) := by
  have h1 := Q.hasDerivAt_eval_y x z y
  have h2 : HasDerivAt (fun w => Q.eval x z w)
      (∑ k : Fin (Q.deg + 1), cpolyAt (Q.coeff k) x z * (((k : ℕ) : ℂ) * y ^ ((k : ℕ) - 1))) y := by
    unfold CurvePoly.eval
    exact HasDerivAt.fun_sum (fun k _ => (hasDerivAt_pow (k : ℕ) y).const_mul (cpolyAt (Q.coeff k) x z))
  exact h1.unique h2

theorem CurvePoly.hasDerivAt_eval_comp_z (Q : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) (Y : ℂ → ℂ)
    (Y' : ℂ) (hY : HasDerivAt Y Y' z) :
    HasDerivAt (fun z' => Q.eval x z' (Y z'))
      ((Q.pder .z).eval x z (Y z) + (Q.pder .y).eval x z (Y z) * Y') z := by
  have hk : ∀ k : Fin (Q.deg + 1), HasDerivAt (fun z' => cpolyAt (Q.coeff k) x z' * (Y z') ^ (k : ℕ))
      (cpolyAt (ClosedFormComplexPolynomial.pder .z (Q.coeff k)) x z * (Y z) ^ (k : ℕ) +
        cpolyAt (Q.coeff k) x z * ((((k : ℕ) : ℂ) * (Y z) ^ ((k : ℕ) - 1)) * Y')) z :=
    fun k => (hasDerivAt_cpolyAt_z _ x z).mul ((hasDerivAt_pow (k : ℕ) (Y z)).comp z hY)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hk k)
  refine hs.congr_deriv ?_
  rw [eval_pder_y_fin, Finset.sum_mul]
  show _ = (∑ k : Fin (Q.deg + 1), cpolyAt (ClosedFormComplexPolynomial.pder .z (Q.coeff k)) x z * Y z ^ (k : ℕ)) + _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem CurvePoly.hasDerivAt_eval_comp_x (Q : CurvePoly n) (x : Fin n → ℝ) (j : Fin n) (z : ℂ)
    (Y : ℝ → ℂ) (Y' : ℂ) (hY : HasDerivAt Y Y' (x j)) :
    HasDerivAt (fun r : ℝ => Q.eval (Function.update x j r) z (Y r))
      ((Q.pder (.x j)).eval x z (Y (x j)) + (Q.pder .y).eval x z (Y (x j)) * Y') (x j) := by
  have hk : ∀ k : Fin (Q.deg + 1),
      HasDerivAt (fun r : ℝ => cpolyAt (Q.coeff k) (Function.update x j r) z * (Y r) ^ (k : ℕ))
      (cpolyAt (ClosedFormComplexPolynomial.pder (.x j) (Q.coeff k)) x z * (Y (x j)) ^ (k : ℕ) +
        cpolyAt (Q.coeff k) x z * ((((k : ℕ) : ℂ) * (Y (x j)) ^ ((k : ℕ) - 1)) * Y')) (x j) := by
    intro k
    have hp := (hasDerivAt_pow (k : ℕ) (Y (x j))).scomp (x j) hY
    have hm := (hasDerivAt_cpolyAt_x (Q.coeff k) j x z).mul hp
    refine hm.congr_deriv ?_
    simp only [smul_eq_mul, Function.update_eq_self, Function.comp]
    ring
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hk k)
  refine hs.congr_deriv ?_
  rw [eval_pder_y_fin, Finset.sum_mul]
  show _ = (∑ k : Fin (Q.deg + 1), cpolyAt (ClosedFormComplexPolynomial.pder (.x j) (Q.coeff k)) x z * Y (x j) ^ (k : ℕ)) + _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The algebra of the quotient rule on the surface. -/
theorem surface_algebra (N Nv Ny D Dv Dy Pv Py Y' : ℂ) (hD : D ≠ 0) (hPy : Py ≠ 0)
    (hrel : Pv + Py * Y' = 0) :
    ((Nv + Ny * Y') * D - N * (Dv + Dy * Y')) / D ^ 2 =
      (((Nv * D - N * Dv) * Py - (Ny * D - N * Dy) * Pv) / (D * D * Py)) := by
  have hPv : Pv = -(Py * Y') := by linear_combination hrel
  rw [hPv]
  field_simp
  ring



theorem CurveFun.surfaceDeriv_spec_z_proved (P : CurvePoly n) (R : CurveFun n)
    {x : Fin n → ℝ} {z y : ℂ}
    (hP : P.eval x z y = 0) (hy : (P.pder .y).eval x z y ≠ 0) (hD : R.den.eval x z y ≠ 0)
    (Y : ℂ → ℂ) (hY : ∀ᶠ z' in nhds z, P.eval x z' (Y z') = 0)
    (hdiff : DifferentiableAt ℂ Y z) (hYz : Y z = y) :
    HasDerivAt (fun z' => R.value x z' (Y z')) ((R.surfaceDeriv P .z).value x z y) z := by
  subst hYz
  have hY' := hdiff.hasDerivAt
  have hPc := P.hasDerivAt_eval_comp_z x z Y (deriv Y z) hY'
  have hP0 : HasDerivAt (fun z' => P.eval x z' (Y z')) 0 z :=
    (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq hY
  have hrel := hPc.unique hP0
  have hN := R.num.hasDerivAt_eval_comp_z x z Y (deriv Y z) hY'
  have hDd := R.den.hasDerivAt_eval_comp_z x z Y (deriv Y z) hY'
  have hdiv := hN.div hDd hD
  have e1 : (R.surfaceDeriv P .z).value x z (Y z) =
      (((R.num.pder .z).eval x z (Y z) * R.den.eval x z (Y z) -
          R.num.eval x z (Y z) * (R.den.pder .z).eval x z (Y z)) * (P.pder .y).eval x z (Y z) -
        ((R.num.pder .y).eval x z (Y z) * R.den.eval x z (Y z) -
          R.num.eval x z (Y z) * (R.den.pder .y).eval x z (Y z)) * (P.pder .z).eval x z (Y z)) /
        (R.den.eval x z (Y z) * R.den.eval x z (Y z) * (P.pder .y).eval x z (Y z)) := by
    simp only [CurveFun.value, CurveFun.surfaceDeriv, CurvePoly.eval_sub, CurvePoly.eval_mul]
  refine hdiv.congr_deriv ?_
  rw [e1]
  exact surface_algebra _ _ _ _ _ _ _ _ _ hD hy hrel

theorem CurveFun.surfaceDeriv_spec_proved (P : CurvePoly n) (R : CurveFun n) (j : Fin n)
    {x : Fin n → ℝ} {z y : ℂ}
    (hP : P.eval x z y = 0) (hy : (P.pder .y).eval x z y ≠ 0) (hD : R.den.eval x z y ≠ 0)
    (Y : (Fin n → ℝ) → ℂ) (hY : ∀ᶠ x' in nhds x, P.eval x' z (Y x') = 0)
    (hdiff : DifferentiableAt ℝ Y x) (hYx : Y x = y) :
    HasDerivAt (fun r : ℝ => R.value (Function.update x j r) z (Y (Function.update x j r)))
      ((R.surfaceDeriv P (.x j)).value x z y) (x j) := by
  have hu : HasDerivAt (fun r : ℝ => Function.update x j r) (Pi.single j (1 : ℝ)) (x j) := by
    rw [hasDerivAt_pi]
    intro i
    by_cases h : i = j
    · subst h
      simpa using hasDerivAt_id' (x i)
    · simpa [Function.update_of_ne h, Pi.single_eq_of_ne h] using hasDerivAt_const (x j) (x i)
  have hl : HasFDerivAt Y (fderiv ℝ Y x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]; exact hdiff.hasFDerivAt
  have hYr := hl.comp_hasDerivAt (x j) hu
  set Y' := fderiv ℝ Y x (Pi.single j (1 : ℝ)) with hY'
  have hY2 : ∀ᶠ x' in nhds (Function.update x j (x j)), P.eval x' z (Y x') = 0 := by
    rw [Function.update_eq_self]; exact hY
  have hev : ∀ᶠ r in nhds (x j), P.eval (Function.update x j r) z (Y (Function.update x j r)) = 0 :=
    hu.continuousAt.eventually hY2
  have hPc := P.hasDerivAt_eval_comp_x x j z (fun r => Y (Function.update x j r)) Y' hYr
  have hP0 : HasDerivAt (fun r : ℝ => P.eval (Function.update x j r) z (Y (Function.update x j r))) 0 (x j) :=
    (hasDerivAt_const (x j) (0 : ℂ)).congr_of_eventuallyEq hev
  have hrel := hPc.unique hP0
  have hN := R.num.hasDerivAt_eval_comp_x x j z (fun r => Y (Function.update x j r)) Y' hYr
  have hDd := R.den.hasDerivAt_eval_comp_x x j z (fun r => Y (Function.update x j r)) Y' hYr
  have hD' : R.den.eval (Function.update x j (x j)) z (Y (Function.update x j (x j))) ≠ 0 := by
    rw [Function.update_eq_self, hYx]; exact hD
  have hdiv := hN.div hDd hD'
  have e1 : (R.surfaceDeriv P (.x j)).value x z y =
      (((R.num.pder (.x j)).eval x z y * R.den.eval x z y -
          R.num.eval x z y * (R.den.pder (.x j)).eval x z y) * (P.pder .y).eval x z y -
        ((R.num.pder .y).eval x z y * R.den.eval x z y -
          R.num.eval x z y * (R.den.pder .y).eval x z y) * (P.pder (.x j)).eval x z y) /
        (R.den.eval x z y * R.den.eval x z y * (P.pder .y).eval x z y) := by
    simp only [CurveFun.value, CurveFun.surfaceDeriv, CurvePoly.eval_sub, CurvePoly.eval_mul]
  refine hdiv.congr_deriv ?_
  simp only [Function.update_eq_self, hYx] at hrel ⊢
  rw [e1]
  exact surface_algebra _ _ _ _ _ _ _ _ _ hD hy hrel

end

end CatalanCore.Uniform.Decay.Machine
