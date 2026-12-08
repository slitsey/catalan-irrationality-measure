module

public import CatalanCore.Uniform.Decay.Machine.Period.Transform

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# G1-inf: the inversion centred at a point, `z = a + 1/w`

`CurvePoly.translate P a` is `P(z + a, y)`; `CurvePoly.substZ P a κ` is the curve after the inversion centred at
`a` (`z = a + 1/w`, `y = v w^{-κ}`), cleared of denominators: `w^d P(a + 1/w, v w^{-κ})`. With `a` the start of
a ray `z = a + t d`, the ray is `w = 1/(t d)`: radial in the chart. General `y`-degree, no per-root data.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexPolynomial ClosedFormComplexExpr)

section
variable {n : ℕ}

/-- `P(z + a, y)`. -/
def CurvePoly.translate (P : CurvePoly n) (a : ClosedFormComplexExpr n) : CurvePoly n :=
  ⟨P.deg, fun k => ClosedFormComplexPolynomial.subst
    (ClosedFormComplexPolynomial.add ClosedFormComplexPolynomial.zVar (ClosedFormComplexPolynomial.ofExpr a))
    (P.coeff k)⟩

theorem CurvePoly.eval_translate (P : CurvePoly n) (a : ClosedFormComplexExpr n) (x : Fin n → ℝ) (z y : ℂ) :
    (P.translate a).eval x z y = P.eval x (z + cpt x a) y := by
  show ∑ k : Fin (P.deg + 1), cpolyAt (ClosedFormComplexPolynomial.subst
    (ClosedFormComplexPolynomial.add ClosedFormComplexPolynomial.zVar
      (ClosedFormComplexPolynomial.ofExpr a)) (P.coeff k)) x z * y ^ (k : ℕ) =
    ∑ k : Fin (P.deg + 1), cpolyAt (P.coeff k) x (z + cpt x a) * y ^ (k : ℕ)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cpolyAt_subst, cpolyAt_add, cpolyAt_zVar, cpolyAt_ofExpr]

/-- The curve after the inversion centred at `a`: `z = a + 1/w`, `y = v w^{-κ}`, cleared of denominators. -/
def CurvePoly.substZ (P : CurvePoly n) (a : ClosedFormComplexExpr n) (κ : ℤ) : CurvePoly n :=
  (P.translate a).inf κ

/-- the clearing exponent of `substZ`. -/
def CurvePoly.substZDegree (P : CurvePoly n) (a : ClosedFormComplexExpr n) (κ : ℤ) : ℕ :=
  (P.translate a).infDegree κ

theorem CurvePoly.substZ_eval (P : CurvePoly n) (a : ClosedFormComplexExpr n) (κ : ℤ) (x : Fin n → ℝ)
    {w v : ℂ} (hw : w ≠ 0) :
    (P.substZ a κ).eval x w v = w ^ (P.substZDegree a κ) * P.eval x (cpt x a + w⁻¹) (v * w ^ (-κ)) := by
  unfold CurvePoly.substZ CurvePoly.substZDegree
  rw [CurvePoly.inf_eval_proved _ κ x hw, CurvePoly.eval_translate, add_comm]

/-- the curve-level reduction of an end at infinity, centred at `a`: the point `(a + 1/w, v w^{-κ})` is on `P`
iff `(w, v)` is on the inverted curve. -/
theorem CurvePoly.substZ_branch (P : CurvePoly n) (a : ClosedFormComplexExpr n) (κ : ℤ) (x : Fin n → ℝ)
    {w v : ℂ} (hw : w ≠ 0) :
    (P.substZ a κ).eval x w v = 0 ↔ P.eval x (cpt x a + w⁻¹) (v * w ^ (-κ)) = 0 := by
  rw [CurvePoly.substZ_eval P a κ x hw]
  simp [hw]

/-! ### The ray inversion `z = a + d / w` (the ray's own parameter `t = 1/w`) -/

/-- `P(d z, y)`. -/
def CurvePoly.scaleZ (P : CurvePoly n) (d : ClosedFormComplexExpr n) : CurvePoly n :=
  ⟨P.deg, fun k => ClosedFormComplexPolynomial.subst
    (ClosedFormComplexPolynomial.mul (ClosedFormComplexPolynomial.ofExpr d) ClosedFormComplexPolynomial.zVar)
    (P.coeff k)⟩

theorem CurvePoly.eval_scaleZ (P : CurvePoly n) (d : ClosedFormComplexExpr n) (x : Fin n → ℝ) (z y : ℂ) :
    (P.scaleZ d).eval x z y = P.eval x (cpt x d * z) y := by
  show ∑ k : Fin (P.deg + 1), cpolyAt (ClosedFormComplexPolynomial.subst
    (ClosedFormComplexPolynomial.mul (ClosedFormComplexPolynomial.ofExpr d)
      ClosedFormComplexPolynomial.zVar) (P.coeff k)) x z * y ^ (k : ℕ) =
    ∑ k : Fin (P.deg + 1), cpolyAt (P.coeff k) x (cpt x d * z) * y ^ (k : ℕ)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cpolyAt_subst, cpolyAt_mul, cpolyAt_ofExpr, cpolyAt_zVar]

/-- The curve after the inversion along the ray `z = a + t d`, `t = 1/w`, `y = v w^{-κ}`, cleared of
denominators: `w^D P(a + d/w, v w^{-κ})`. A ray from `a` is then the real segment `w ∈ (0, 1/t₀]`. -/
def CurvePoly.substRay (P : CurvePoly n) (a d : ClosedFormComplexExpr n) (κ : ℤ) : CurvePoly n :=
  (((P.translate a).scaleZ d)).inf κ

def CurvePoly.substRayDegree (P : CurvePoly n) (a d : ClosedFormComplexExpr n) (κ : ℤ) : ℕ :=
  ((P.translate a).scaleZ d).infDegree κ

theorem CurvePoly.substRay_eval (P : CurvePoly n) (a d : ClosedFormComplexExpr n) (κ : ℤ) (x : Fin n → ℝ)
    {w v : ℂ} (hw : w ≠ 0) :
    (P.substRay a d κ).eval x w v =
      w ^ (P.substRayDegree a d κ) * P.eval x (cpt x a + cpt x d * w⁻¹) (v * w ^ (-κ)) := by
  unfold CurvePoly.substRay CurvePoly.substRayDegree
  rw [CurvePoly.inf_eval_proved _ κ x hw, CurvePoly.eval_scaleZ, CurvePoly.eval_translate, add_comm]

theorem CurvePoly.substRay_branch (P : CurvePoly n) (a d : ClosedFormComplexExpr n) (κ : ℤ) (x : Fin n → ℝ)
    {w v : ℂ} (hw : w ≠ 0) :
    (P.substRay a d κ).eval x w v = 0 ↔
      P.eval x (cpt x a + cpt x d * w⁻¹) (v * w ^ (-κ)) = 0 := by
  rw [CurvePoly.substRay_eval P a d κ x hw]
  simp [hw]

/-- the `y`-derivative of the inverted curve. -/
theorem CurvePoly.substRay_pder_y (P : CurvePoly n) (a d : ClosedFormComplexExpr n) (κ : ℤ) (x : Fin n → ℝ)
    {w v : ℂ} (hw : w ≠ 0) :
    ((P.substRay a d κ).pder .y).eval x w v =
      w ^ (P.substRayDegree a d κ) * w ^ (-κ) *
        (P.pder .y).eval x (cpt x a + cpt x d * w⁻¹) (v * w ^ (-κ)) := by
  have h1 := (P.substRay a d κ).hasDerivAt_eval_y x w v
  have h2 : HasDerivAt (fun v : ℂ => (P.substRay a d κ).eval x w v)
      (w ^ (P.substRayDegree a d κ) * w ^ (-κ) *
        (P.pder .y).eval x (cpt x a + cpt x d * w⁻¹) (v * w ^ (-κ))) v := by
    have hf : (fun v : ℂ => (P.substRay a d κ).eval x w v) = fun v : ℂ =>
        w ^ (P.substRayDegree a d κ) * P.eval x (cpt x a + cpt x d * w⁻¹) (v * w ^ (-κ)) :=
      funext fun v => P.substRay_eval a d κ x hw
    rw [hf]
    have h3 := (P.hasDerivAt_eval_y x (cpt x a + cpt x d * w⁻¹) (v * w ^ (-κ))).comp v
      ((hasDerivAt_id v).mul_const (w ^ (-κ)))
    have h4 := h3.const_mul (w ^ (P.substRayDegree a d κ))
    exact h4.congr_deriv (by ring)
  exact h1.unique h2

/-- the transformed differential coefficient `R(a + d/w, v w^{-κ}) · (-d/w²)` (`dz = -d dw / w²`), as a
`CurveFun`: `(-d w^{D_d} N̂) / (w^{D_n + 2} D̂)`. -/
def CurveFun.substRay (R : CurveFun n) (a d : ClosedFormComplexExpr n) (κ : ℤ) : CurveFun n :=
  ⟨CurvePoly.smul (ClosedFormComplexPolynomial.neg (ClosedFormComplexPolynomial.mul
      (ClosedFormComplexPolynomial.ofExpr d)
      (ClosedFormComplexPolynomial.pow ClosedFormComplexPolynomial.zVar (R.den.substRayDegree a d κ))))
    (R.num.substRay a d κ),
   CurvePoly.smul (ClosedFormComplexPolynomial.pow ClosedFormComplexPolynomial.zVar
      (R.num.substRayDegree a d κ + 2)) (R.den.substRay a d κ)⟩

theorem CurveFun.substRay_value (R : CurveFun n) (a d : ClosedFormComplexExpr n) (κ : ℤ) (x : Fin n → ℝ)
    {w v : ℂ} (hw : w ≠ 0) :
    (R.substRay a d κ).value x w v =
      R.value x (cpt x a + cpt x d * w⁻¹) (v * w ^ (-κ)) * (-(cpt x d) / w ^ 2) := by
  unfold CurveFun.substRay CurveFun.value
  simp only [CurvePoly.eval_smul, cpolyAt_neg, cpolyAt_mul, cpolyAt_ofExpr, cpolyAt_pow, cpolyAt_zVar,
    CurvePoly.substRay_eval _ _ _ _ x hw]
  set N := R.num.eval x (cpt x a + cpt x d * w⁻¹) (v * w ^ (-κ))
  set D := R.den.eval x (cpt x a + cpt x d * w⁻¹) (v * w ^ (-κ))
  by_cases hD : D = 0
  · simp [hD]
  · have hw2 : w ≠ 0 := hw
    field_simp
    ring

end
end CatalanCore.Uniform.Decay.Machine
