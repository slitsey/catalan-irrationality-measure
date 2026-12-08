module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartStart
public import CatalanCore.Uniform.Decay.Machine.Period.Surface

@[expose] public section

/-!# DF05 pw-charts: `chartDeriv` (D131), the derivative integrand of a leg

For a leg `z(t, x) = z₀(x) + t v(x)` with `v = z₁ - z₀` and the lifted root `y(t, x)` of `P(z, y; x) = 0`,
the `t`-fixed derivative of the leg integrand is

  `∂_j [R(z, y; x) · v] = ( D_{x_j} R + D_z R · ∂_j z + R · ∂_j v / v ) · v`,   `∂_j z = ∂_j z₀ + t ∂_j v`,

where `D_w R = R_w - R_y P_w / P_y` is `CurveFun.surfaceDeriv` (PERIOD-SPEC §9.7, D130/D131). At fixed
parameter `t` the cut-offs `t₁` and `1 - ε` of the tail do not move, so the derivative of the truncated tail
integral is the truncated tail integral of the derivative integrand `R̃_j · v`, again a chart integrand
`R̃_j(z, y) · velocity` of the same type. `CurveFun.legDeriv` builds `R̃_j` as a `CurveFun` over `(z, y)` with
closed-form polynomial coefficients (`∂_j z` is written with `t = (z - z₀)/v`), and `chartDeriv?` is the
existing tail enclosure `tailEnclosure?` applied to the form whose second derivative is `R̃_j` (so
`EndChart.valid`, the Laurent/Taylor balls and T9 apply unchanged). It REPLACES the abstaining
`CurveFun.chartDeriv` of `Assemble` (and with it every use of the dead `LTModel`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology

section
variable {n : ℕ}

theorem CurvePoly.eval_const (c : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z y : ℂ) :
    (CurvePoly.const c).eval x z y = cpolyAt c x z := by
  unfold CurvePoly.eval CurvePoly.const
  exact (Fin.sum_univ_one _).trans (by simp)

/-- A coefficient polynomial as a rational function of `(z, y)`. -/
def CurveFun.ofCFP (c : ClosedFormComplexPolynomial n) : CurveFun n :=
  ⟨CurvePoly.const c, CurvePoly.const ClosedFormComplexPolynomial.one⟩

/-- Sum and product of rational functions (no reduction). -/
def CurveFun.addC (R S : CurveFun n) : CurveFun n :=
  ⟨R.num * S.den + S.num * R.den, R.den * S.den⟩

def CurveFun.mulC (R S : CurveFun n) : CurveFun n := ⟨R.num * S.num, R.den * S.den⟩

theorem CurveFun.value_ofCFP (c : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z y : ℂ) :
    (CurveFun.ofCFP c).value x z y = cpolyAt c x z := by
  simp [CurveFun.value, CurveFun.ofCFP, CurvePoly.eval_const, cpolyAt_one]

theorem CurveFun.den_addC (R S : CurveFun n) (x : Fin n → ℝ) (z y : ℂ) :
    (R.addC S).den.eval x z y = R.den.eval x z y * S.den.eval x z y := by
  simp [CurveFun.addC, CurvePoly.eval_mul]

theorem CurveFun.den_mulC (R S : CurveFun n) (x : Fin n → ℝ) (z y : ℂ) :
    (R.mulC S).den.eval x z y = R.den.eval x z y * S.den.eval x z y := by
  simp [CurveFun.mulC, CurvePoly.eval_mul]

theorem CurveFun.value_addC (R S : CurveFun n) (x : Fin n → ℝ) (z y : ℂ)
    (hR : R.den.eval x z y ≠ 0) (hS : S.den.eval x z y ≠ 0) :
    (R.addC S).value x z y = R.value x z y + S.value x z y := by
  unfold CurveFun.value
  have e : (R.addC S).num.eval x z y = R.num.eval x z y * S.den.eval x z y +
      S.num.eval x z y * R.den.eval x z y := by
    simp [CurveFun.addC, CurvePoly.eval_add, CurvePoly.eval_mul]
  rw [e, CurveFun.den_addC]
  field_simp

theorem CurveFun.value_mulC (R S : CurveFun n) (x : Fin n → ℝ) (z y : ℂ) :
    (R.mulC S).value x z y = R.value x z y * S.value x z y := by
  unfold CurveFun.value
  have e : (R.mulC S).num.eval x z y = R.num.eval x z y * S.num.eval x z y := by
    simp [CurveFun.mulC, CurvePoly.eval_mul]
  rw [e, CurveFun.den_mulC, mul_div_mul_comm]

/-- `∂_j z · v` along the leg, as a coefficient polynomial: `v ∂_j z₀ + (z - z₀) ∂_j v`. -/
def legDz {n : ℕ} (j : Fin n) (z₀ v : ClosedFormComplexPolynomial n) : ClosedFormComplexPolynomial n :=
  ClosedFormComplexPolynomial.add
    (ClosedFormComplexPolynomial.mul v (ClosedFormComplexPolynomial.pder (.x j) z₀))
    (ClosedFormComplexPolynomial.mul
      (ClosedFormComplexPolynomial.add ClosedFormComplexPolynomial.zVar (ClosedFormComplexPolynomial.neg z₀))
      (ClosedFormComplexPolynomial.pder (.x j) v))

/-- D131 (the derivative integrand, general `y`-degree): `D_{x_j} R + D_z R · ∂_j z + R · ∂_j v / v` as a
`CurveFun`, for the leg with start polynomial `z₀` and velocity polynomial `v`. -/
def CurveFun.legDeriv (P : CurvePoly n) (R : CurveFun n) (j : Fin n)
    (z₀ v : ClosedFormComplexPolynomial n) : CurveFun n :=
  (R.surfaceDeriv P (.x j)).addC
    (((R.surfaceDeriv P .z).mulC ⟨CurvePoly.const (legDz j z₀ v), CurvePoly.const v⟩).addC
      ⟨R.num * CurvePoly.const (ClosedFormComplexPolynomial.pder (.x j) v),
        R.den * CurvePoly.const v⟩)

/-- Algebraic soundness of `legDeriv` (the value is the total derivative expression): at a point `(z, y)` of
the leg, `z = z₀ + t v`, with `P_y ≠ 0`, `den R ≠ 0`, `v ≠ 0`,
`legDeriv.value = D_{x_j} R + D_z R · (∂_j z₀ + t ∂_j v) + R · ∂_j v / v`. -/
theorem CurveFun.legDeriv_value (P : CurvePoly n) (R : CurveFun n) (j : Fin n)
    (z₀ v : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z y t : ℂ)
    (hD : R.den.eval x z y ≠ 0) (hy : (P.pder .y).eval x z y ≠ 0) (hv : cpolyAt v x z ≠ 0)
    (hz : z = cpolyAt z₀ x z + t * cpolyAt v x z) :
    (R.legDeriv P j z₀ v).value x z y =
      (R.surfaceDeriv P (.x j)).value x z y +
        (R.surfaceDeriv P .z).value x z y *
          (cpolyAt (ClosedFormComplexPolynomial.pder (.x j) z₀) x z +
            t * cpolyAt (ClosedFormComplexPolynomial.pder (.x j) v) x z) +
        R.value x z y * (cpolyAt (ClosedFormComplexPolynomial.pder (.x j) v) x z / cpolyAt v x z) := by
  have hsd : (R.surfaceDeriv P .z).den.eval x z y ≠ 0 := by
    simp only [CurveFun.surfaceDeriv, CurvePoly.eval_mul]
    exact mul_ne_zero (mul_ne_zero hD hD) hy
  have hsx : (R.surfaceDeriv P (.x j)).den.eval x z y ≠ 0 := by
    simp only [CurveFun.surfaceDeriv, CurvePoly.eval_mul]
    exact mul_ne_zero (mul_ne_zero hD hD) hy
  have hdenA : (CurveFun.mk (CurvePoly.const (legDz j z₀ v)) (CurvePoly.const v)).den.eval x z y ≠ 0 := by
    simpa [CurvePoly.eval_const] using hv
  have hdenB : (CurveFun.mk (R.num * CurvePoly.const (ClosedFormComplexPolynomial.pder (.x j) v))
      (R.den * CurvePoly.const v)).den.eval x z y ≠ 0 := by
    simp only [CurvePoly.eval_mul, CurvePoly.eval_const]
    exact mul_ne_zero hD hv
  have hA : (CurveFun.mk (CurvePoly.const (legDz j z₀ v)) (CurvePoly.const v)).value x z y =
      cpolyAt (ClosedFormComplexPolynomial.pder (.x j) z₀) x z +
        t * cpolyAt (ClosedFormComplexPolynomial.pder (.x j) v) x z := by
    simp only [CurveFun.value, CurvePoly.eval_const, legDz, cpolyAt_add, cpolyAt_mul, cpolyAt_neg,
      cpolyAt_zVar]
    field_simp
    have : z + -cpolyAt z₀ x z = t * cpolyAt v x z := by linear_combination hz
    rw [this]; ring
  have hB : (CurveFun.mk (R.num * CurvePoly.const (ClosedFormComplexPolynomial.pder (.x j) v))
      (R.den * CurvePoly.const v)).value x z y =
      R.value x z y * (cpolyAt (ClosedFormComplexPolynomial.pder (.x j) v) x z / cpolyAt v x z) := by
    simp only [CurveFun.value, CurvePoly.eval_mul, CurvePoly.eval_const]
    field_simp
  have hmul : ((R.surfaceDeriv P .z).mulC
      ⟨CurvePoly.const (legDz j z₀ v), CurvePoly.const v⟩).den.eval x z y ≠ 0 := by
    rw [CurveFun.den_mulC]; exact mul_ne_zero hsd hdenA
  have hBA : (((R.surfaceDeriv P .z).mulC ⟨CurvePoly.const (legDz j z₀ v), CurvePoly.const v⟩).addC
      ⟨R.num * CurvePoly.const (ClosedFormComplexPolynomial.pder (.x j) v),
        R.den * CurvePoly.const v⟩).den.eval x z y ≠ 0 := by
    rw [CurveFun.den_addC]; exact mul_ne_zero hmul hdenB
  unfold CurveFun.legDeriv
  rw [CurveFun.value_addC _ _ x z y hsx hBA, CurveFun.value_addC _ _ x z y hmul hdenB,
    CurveFun.value_mulC, hA, hB]
  ring

end

/-- The velocity of the leg as a polynomial: `finish` for a ray, `finish - start` otherwise. -/
def LegSpec.velPoly {n : ℕ} (l : LegSpec n) : ClosedFormComplexPolynomial n :=
  match l.shape with
  | .ray => ClosedFormComplexPolynomial.ofExpr l.finish
  | _ => ClosedFormComplexPolynomial.add (ClosedFormComplexPolynomial.ofExpr l.finish)
          (ClosedFormComplexPolynomial.neg (ClosedFormComplexPolynomial.ofExpr l.start))

theorem LegSpec.velPoly_eval {n : ℕ} (l : LegSpec n) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt l.velPoly x z = (l.at x).velocity := by
  rcases hs : l.shape with _ | _ | _ <;>
    simp [LegSpec.velPoly, LegSpec.at, Leg.velocity, hs, cpolyAt_add, cpolyAt_neg, cpolyAt_ofExpr, sub_eq_add_neg]

theorem LegSpec.point_eq {n : ℕ} (l : LegSpec n) (x : Fin n → ℝ) (z : ℂ) (t : ℝ) :
    (l.at x).point t = cpolyAt (ClosedFormComplexPolynomial.ofExpr l.start) x z +
      (t : ℂ) * cpolyAt l.velPoly x z := by
  rw [LegSpec.velPoly_eval, cpolyAt_ofExpr]
  rcases hs : l.shape with _ | _ | _ <;>
    simp [LegSpec.at, Leg.point, Leg.velocity, hs]

/-- The form whose second derivative is the derivative integrand `R̃_j` of the leg `l` (start `z₀`,
velocity `v`); `poly` and everything else are those of `f`. -/
def CurveForm.legDerivForm {n : ℕ} (f : CurveForm n) (l : LegSpec n) (j : Fin n) : CurveForm n :=
  { f with
    secondDerivative := f.secondDerivative.legDeriv f.poly j (ClosedFormComplexPolynomial.ofExpr l.start) l.velPoly }

/-- D131: the chart derivative of the tail of the leg `l` at its END: the tail enclosure of the derivative
integrand (`certD` is the principal-part certificate of the derivative integrand, type-generated). -/
def chartDeriv? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (l : LegSpec n) (j : Fin n)
    (xs : Fin n → FBall) (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (certD : PrincipalCert n) : Option (FBall × FBall × FBall) :=
  tailEnclosure? S st (f.legDerivForm l j) xs tail zr tauS ch .phaseDerivative certD

/-- D131 at the START of a leg: the start tail enclosure (negated reversed tail, `ChartStart`) of the
derivative integrand of the ORIGINAL leg `l` (the chart data are those of the reversed leg). -/
def startChartDeriv? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (l : LegSpec n) (j : Fin n)
    (xs : Fin n → FBall) (head : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (certD : PrincipalCert n) : Option (FBall × FBall × FBall) :=
  startTailEnclosure? S st (f.legDerivForm l j) xs head zr tauS ch .phaseDerivative certD


/-! ## The integrand derivative (D131 against the integrand): joint chain rule along `x_j`

Along the path `r ↦ (x with x_j := r)` the abscissa `z_r = z₀ + t v` moves with `r` and the lifted root
`Y r` too, so the chain rule of `P(x, z, y)` needs all three partials at once (`hasDerivAt_eval_comp_xz`,
from a chain rule for a coefficient polynomial along a path, `hasDerivAt_evalPoly_path`). -/

section path
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem hasDerivAt_evalMonomial_path (V : ℝ → σ → ℂ) (V' : σ → ℂ) {r : ℝ}
    (hV : ∀ i, HasDerivAt (fun s => V s i) (V' i) r) (t : CandidateMonomial σ) :
    HasDerivAt (fun s => CandidatePolynomial.evalMonomial (Rat.castHom ℂ) (V s) t)
      (∑ i, CandidatePolynomial.evalMonomial (Rat.castHom ℂ) (V r) (Eval.dMonomial i t) * V' i) r := by
  have hp : ∀ i ∈ (Finset.univ : Finset σ), HasDerivAt (fun s => V s i ^ t.powers i)
      (((t.powers i : ℕ) : ℂ) * V r i ^ (t.powers i - 1) * V' i) r := by
    intro i _
    have h := (hasDerivAt_pow (t.powers i) (V r i)).scomp r (hV i)
    refine h.congr_deriv ?_
    simp only [smul_eq_mul]; ring
  have hprod := HasDerivAt.fun_finsetProd hp
  have h2 := hprod.const_mul ((t.coeff : ℚ) : ℂ)
  unfold CandidatePolynomial.evalMonomial
  refine h2.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := Eval.evalMonomial_dMonomial i (V r) (V r i) t
  rw [Function.update_eq_self] at e
  unfold CandidatePolynomial.evalMonomial at e
  rw [e]
  simp only [smul_eq_mul]
  ring

theorem hasDerivAt_evalPoly_path (V : ℝ → σ → ℂ) (V' : σ → ℂ) {r : ℝ}
    (hV : ∀ i, HasDerivAt (fun s => V s i) (V' i) r) (p : CandidatePolynomial σ) :
    HasDerivAt (fun s => CandidatePolynomial.eval (Rat.castHom ℂ) (V s) p)
      (∑ i, CandidatePolynomial.eval (Rat.castHom ℂ) (V r) (Eval.dPoly i p) * V' i) r := by
  induction p with
  | nil => simpa [CandidatePolynomial.eval, Eval.dPoly] using hasDerivAt_const r (0 : ℂ)
  | cons t p ih =>
    have h := (hasDerivAt_evalMonomial_path V V' hV t).add ih
    have e : ∀ s, CandidatePolynomial.eval (Rat.castHom ℂ) (V s) (t :: p) =
        CandidatePolynomial.evalMonomial (Rat.castHom ℂ) (V s) t +
          CandidatePolynomial.eval (Rat.castHom ℂ) (V s) p := fun s => by
      simp [CandidatePolynomial.eval]
    have e2 : ∀ i, CandidatePolynomial.eval (Rat.castHom ℂ) (V r) (Eval.dPoly i (t :: p)) =
        CandidatePolynomial.evalMonomial (Rat.castHom ℂ) (V r) (Eval.dMonomial i t) +
          CandidatePolynomial.eval (Rat.castHom ℂ) (V r) (Eval.dPoly i p) := fun i => by
      simp [CandidatePolynomial.eval, Eval.dPoly]
    simp only [e, e2, add_mul, Finset.sum_add_distrib]
    exact h

end path

section pathN
variable {n : ℕ}

theorem hasDerivAt_cpolyAt_path (p : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (j : Fin n)
    (Z : ℝ → ℂ) (Z' : ℂ) (hZ : HasDerivAt Z Z' (x j)) :
    HasDerivAt (fun r : ℝ => cpolyAt p (Function.update x j r) (Z r))
      (cpolyAt (ClosedFormComplexPolynomial.pder (.x j) p) x (Z (x j)) +
        cpolyAt (ClosedFormComplexPolynomial.pder .z p) x (Z (x j)) * Z') (x j) := by
  let V : ℝ → CandidateKept n → ℂ := fun s i =>
    i.elim (Z s) (fun k => (((Function.update x j s) k : ℝ) : ℂ))
  let V' : CandidateKept n → ℂ := fun i => i.elim Z' (fun k => if k = j then (1 : ℂ) else 0)
  have hV : ∀ i, HasDerivAt (fun s => V s i) (V' i) (x j) := by
    intro i
    cases i with
    | none => exact hZ
    | some k =>
      by_cases hk : k = j
      · subst hk
        have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 (x k) :=
          (hasDerivAt_id (x k)).ofReal_comp
        simpa [V, V'] using h1
      · have h1 : HasDerivAt (fun _ : ℝ => ((x k : ℝ) : ℂ)) 0 (x j) := hasDerivAt_const _ _
        simpa [V, V', hk, Function.update_of_ne hk] using h1
  have hV0 : V (x j) = fun i : CandidateKept n => i.elim (Z (x j)) (fun k => (x k : ℂ)) := by
    funext i; cases i <;> simp [V]
  have hsum : ∀ q : CandidatePolynomial (CandidateKept n),
      ∑ i, CandidatePolynomial.eval (Rat.castHom ℂ) (V (x j)) (Eval.dPoly i q) * V' i =
        CandidatePolynomial.eval (Rat.castHom ℂ) (V (x j)) (Eval.dPoly (some j) q) +
        CandidatePolynomial.eval (Rat.castHom ℂ) (V (x j)) (Eval.dPoly none q) * Z' := by
    intro q
    rw [Fintype.sum_option]
    simp only [V', Option.elim_some, Option.elim_none, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have h := hasDerivAt_evalPoly_path V V' hV p.realCoefficients
  have h2 := hasDerivAt_evalPoly_path V V' hV p.imagCoefficients
  have h3 := h.add (h2.const_mul Complex.I)
  refine h3.congr_deriv ?_
  rw [hsum, hsum]
  have e1 : cpolyAt (ClosedFormComplexPolynomial.pder (.x j) p) x (Z (x j)) =
      CandidatePolynomial.eval (Rat.castHom ℂ) (V (x j)) (Eval.dPoly (some j) p.realCoefficients) +
        Complex.I * CandidatePolynomial.eval (Rat.castHom ℂ) (V (x j))
          (Eval.dPoly (some j) p.imagCoefficients) := by
    rw [hV0]; rfl
  have e2 : cpolyAt (ClosedFormComplexPolynomial.pder .z p) x (Z (x j)) =
      CandidatePolynomial.eval (Rat.castHom ℂ) (V (x j)) (Eval.dPoly none p.realCoefficients) +
        Complex.I * CandidatePolynomial.eval (Rat.castHom ℂ) (V (x j))
          (Eval.dPoly none p.imagCoefficients) := by
    rw [hV0]; rfl
  rw [e1, e2]
  ring

/-- Joint chain rule: `r ↦ Q(x[x_j := r], Z r, Y r)`. -/
theorem CurvePoly.hasDerivAt_eval_comp_xz (Q : CurvePoly n) (x : Fin n → ℝ) (j : Fin n)
    (Z Y : ℝ → ℂ) (Z' Y' : ℂ) (hZ : HasDerivAt Z Z' (x j)) (hY : HasDerivAt Y Y' (x j)) :
    HasDerivAt (fun r : ℝ => Q.eval (Function.update x j r) (Z r) (Y r))
      ((Q.pder (.x j)).eval x (Z (x j)) (Y (x j)) + (Q.pder .z).eval x (Z (x j)) (Y (x j)) * Z' +
        (Q.pder .y).eval x (Z (x j)) (Y (x j)) * Y') (x j) := by
  have hk : ∀ k : Fin (Q.deg + 1),
      HasDerivAt (fun r : ℝ => cpolyAt (Q.coeff k) (Function.update x j r) (Z r) * (Y r) ^ (k : ℕ))
      ((cpolyAt (ClosedFormComplexPolynomial.pder (.x j) (Q.coeff k)) x (Z (x j)) +
          cpolyAt (ClosedFormComplexPolynomial.pder .z (Q.coeff k)) x (Z (x j)) * Z') *
            (Y (x j)) ^ (k : ℕ) +
        cpolyAt (Q.coeff k) x (Z (x j)) * ((((k : ℕ) : ℂ) * (Y (x j)) ^ ((k : ℕ) - 1)) * Y')) (x j) := by
    intro k
    have hp := (hasDerivAt_pow (k : ℕ) (Y (x j))).scomp (x j) hY
    have hm := (hasDerivAt_cpolyAt_path (Q.coeff k) x j Z Z' hZ).mul hp
    refine hm.congr_deriv ?_
    simp only [smul_eq_mul, Function.update_eq_self, Function.comp]
    ring
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hk k)
  refine hs.congr_deriv ?_
  rw [CurvePoly.eval_pder_y_fin]
  show _ = (∑ k : Fin (Q.deg + 1), cpolyAt (ClosedFormComplexPolynomial.pder (.x j) (Q.coeff k)) x
      (Z (x j)) * Y (x j) ^ (k : ℕ)) +
    (∑ k : Fin (Q.deg + 1), cpolyAt (ClosedFormComplexPolynomial.pder .z (Q.coeff k)) x
      (Z (x j)) * Y (x j) ^ (k : ℕ)) * Z' +
    (∑ k : Fin (Q.deg + 1), cpolyAt (Q.coeff k) x (Z (x j)) *
      (((k : ℕ) : ℂ) * Y (x j) ^ ((k : ℕ) - 1))) * Y'
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- D131 against the integrand: along `x_j` the integrand `R(z, y) · v` of the leg `z = z₀ + t v` (`Zf r`
the moving abscissa, `Y` a differentiable lift with `P(z, Y) = 0`) has the derivative
`(legDeriv R).value · v`; the velocity factor is `cpolyAt v x_r z`. -/
theorem CurveFun.legDeriv_hasDerivAt (P : CurvePoly n) (R : CurveFun n) (j : Fin n)
    (z₀ v : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z y t : ℂ)
    (hD : R.den.eval x z y ≠ 0) (hy : (P.pder .y).eval x z y ≠ 0) (hv : cpolyAt v x z ≠ 0)
    (hz : z = cpolyAt z₀ x z + t * cpolyAt v x z)
    (Zf : ℝ → ℂ) (hZf : ∀ r, Zf r = cpolyAt z₀ (Function.update x j r) z +
      t * cpolyAt v (Function.update x j r) z)
    (Y : ℝ → ℂ) (Y' : ℂ) (hY : HasDerivAt Y Y' (x j)) (hYx : Y (x j) = y)
    (hP : ∀ᶠ r in nhds (x j), P.eval (Function.update x j r) (Zf r) (Y r) = 0) :
    HasDerivAt (fun r : ℝ => R.value (Function.update x j r) (Zf r) (Y r) *
        cpolyAt v (Function.update x j r) z)
      ((R.legDeriv P j z₀ v).value x z y * cpolyAt v x z) (x j) := by
  set Z' : ℂ := cpolyAt (ClosedFormComplexPolynomial.pder (.x j) z₀) x z +
    t * cpolyAt (ClosedFormComplexPolynomial.pder (.x j) v) x z with hZ'
  have hZfun : Zf = fun r => cpolyAt z₀ (Function.update x j r) z +
      t * cpolyAt v (Function.update x j r) z := funext hZf
  have hZd : HasDerivAt Zf Z' (x j) := by
    rw [hZfun]
    exact (hasDerivAt_cpolyAt_x z₀ j x z).add ((hasDerivAt_cpolyAt_x v j x z).const_mul t)
  have hZ0 : Zf (x j) = z := by
    rw [hZf, Function.update_eq_self]; exact hz.symm
  have hP' : HasDerivAt (fun r : ℝ => P.eval (Function.update x j r) (Zf r) (Y r)) 0 (x j) :=
    (hasDerivAt_const (x j) (0 : ℂ)).congr_of_eventuallyEq hP
  have hPc := P.hasDerivAt_eval_comp_xz x j Zf Y Z' Y' hZd hY
  have hrel := hPc.unique hP'
  have hN := R.num.hasDerivAt_eval_comp_xz x j Zf Y Z' Y' hZd hY
  have hDd := R.den.hasDerivAt_eval_comp_xz x j Zf Y Z' Y' hZd hY
  rw [hZ0, hYx] at hrel hN hDd
  have hD' : R.den.eval (Function.update x j (x j)) (Zf (x j)) (Y (x j)) ≠ 0 := by
    rw [Function.update_eq_self, hZ0, hYx]; exact hD
  have hdiv := hN.div hDd hD'
  have hmul := hdiv.mul (hasDerivAt_cpolyAt_x v j x z)
  rw [Function.update_eq_self, hZ0, hYx] at hmul
  have hmul' : HasDerivAt (fun r : ℝ => R.value (Function.update x j r) (Zf r) (Y r) *
        cpolyAt v (Function.update x j r) z) _ (x j) := hmul
  refine hmul'.congr_deriv ?_
  simp only [Pi.div_apply, Function.update_eq_self, hZ0, hYx]
  rw [CurveFun.legDeriv_value P R j z₀ v x z y t hD hy hv hz]
  have hsa := surface_algebra (R.num.eval x z y)
    ((R.num.pder (.x j)).eval x z y + (R.num.pder .z).eval x z y * Z') ((R.num.pder .y).eval x z y)
    (R.den.eval x z y) ((R.den.pder (.x j)).eval x z y + (R.den.pder .z).eval x z y * Z')
    ((R.den.pder .y).eval x z y) ((P.pder (.x j)).eval x z y + (P.pder .z).eval x z y * Z')
    ((P.pder .y).eval x z y) Y' hD hy hrel
  have esx : (R.surfaceDeriv P (.x j)).value x z y =
      (((R.num.pder (.x j)).eval x z y * R.den.eval x z y -
          R.num.eval x z y * (R.den.pder (.x j)).eval x z y) * (P.pder .y).eval x z y -
        ((R.num.pder .y).eval x z y * R.den.eval x z y -
          R.num.eval x z y * (R.den.pder .y).eval x z y) * (P.pder (.x j)).eval x z y) /
        (R.den.eval x z y * R.den.eval x z y * (P.pder .y).eval x z y) := by
    simp only [CurveFun.value, CurveFun.surfaceDeriv, CurvePoly.eval_sub, CurvePoly.eval_mul]
  have esz : (R.surfaceDeriv P .z).value x z y =
      (((R.num.pder .z).eval x z y * R.den.eval x z y -
          R.num.eval x z y * (R.den.pder .z).eval x z y) * (P.pder .y).eval x z y -
        ((R.num.pder .y).eval x z y * R.den.eval x z y -
          R.num.eval x z y * (R.den.pder .y).eval x z y) * (P.pder .z).eval x z y) /
        (R.den.eval x z y * R.den.eval x z y * (P.pder .y).eval x z y) := by
    simp only [CurveFun.value, CurveFun.surfaceDeriv, CurvePoly.eval_sub, CurvePoly.eval_mul]
  have hval : R.value x z y = R.num.eval x z y / R.den.eval x z y := rfl
  rw [hsa, esx, esz, hval]
  have hPy := hy
  simp only [hZ']
  field_simp
  ring

end pathN

/-- D131 against the integrand at the leg level: along `x_j` the integrand `F''(z(t), y) · velocity` of the
leg `l` at fixed `t` (`Y` a differentiable lift with `P = 0` along the path) has the derivative
`(legDerivForm).secondDerivative.value · velocity`. -/
theorem CurveForm.legDerivForm_hasDerivAt {n : ℕ} (f : CurveForm n) (l : LegSpec n) (j : Fin n)
    (x : Fin n → ℝ) (t : ℝ) (Y : ℝ → ℂ) (Y' : ℂ) (hY : HasDerivAt Y Y' (x j))
    (hD : f.secondDerivative.den.eval x ((l.at x).point t) (Y (x j)) ≠ 0)
    (hy : (f.poly.pder .y).eval x ((l.at x).point t) (Y (x j)) ≠ 0) (hv : (l.at x).velocity ≠ 0)
    (hP : ∀ᶠ r in nhds (x j), f.poly.eval (Function.update x j r)
      ((l.at (Function.update x j r)).point t) (Y r) = 0) :
    HasDerivAt (fun r : ℝ => f.secondDerivative.value (Function.update x j r)
        ((l.at (Function.update x j r)).point t) (Y r) * (l.at (Function.update x j r)).velocity)
      ((f.legDerivForm l j).secondDerivative.value x ((l.at x).point t) (Y (x j)) * (l.at x).velocity)
      (x j) := by
  set z := (l.at x).point t with hzdef
  have hvz : ∀ r : ℝ, (l.at (Function.update x j r)).velocity =
      cpolyAt l.velPoly (Function.update x j r) z := fun r => (LegSpec.velPoly_eval _ _ _).symm
  have h := CurveFun.legDeriv_hasDerivAt f.poly f.secondDerivative j
    (ClosedFormComplexPolynomial.ofExpr l.start) l.velPoly x z (Y (x j)) (t : ℂ) hD hy
    (by rw [LegSpec.velPoly_eval]; exact hv) (LegSpec.point_eq l x z t)
    (fun r => (l.at (Function.update x j r)).point t)
    (fun r => LegSpec.point_eq l (Function.update x j r) z t |>.trans (by
      rw [LegSpec.velPoly_eval]))
    Y Y' hY rfl hP
  simp only [hvz] at h ⊢
  rw [LegSpec.velPoly_eval] at h
  exact h

/-- Soundness of `chartDeriv?` (D131) against the redesigned `tailEnclosure?`: the derivative tail enclosure
contains the finite part of the derivative integrand's tail integral (T9 for the derivative form). -/
theorem chartDeriv?_sound {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (certD : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (j : Fin n) (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS) {I F' F : FBall}
    (hI : chartDeriv? S st f l j (b.toBalls S) tail zr tauS ch certD = some (I, F', F))
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioo (tail.t₀ : ℝ) 1))
    (hs : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t)) :
    ∃ (P : Polynomial ℂ) (r L : ℂ), 0 < ch.e ∧
      HasFinitePartE ch.e (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        (f.legDerivForm l j).secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity)
        P r L ∧ I.Contains S L :=
  finitePart_chart (f.legDerivForm l j) hS st b certD hx l tail zr tauS ch htd hI ht01 ht1 htube s hsc hs hdisc

/-- Soundness of `startChartDeriv?`: the start tail enclosure of the derivative integrand contains the finite
part of `∫_ε^{t₀}` of the derivative integrand. -/
theorem startChartDeriv?_sound {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (certD : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (j : Fin n) (head : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS) {I F' F : FBall}
    (hI : startChartDeriv? S st f l j (b.toBalls S) head zr tauS ch certD = some (I, F', F))
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ))
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioo 0 (head.t₁ : ℝ)))
    (hs : ∀ t ∈ Set.Ioo (0 : ℝ) head.t₁, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (s.y t)) :
    ∃ (P : Polynomial ℂ) (r L : ℂ), 0 < ch.e ∧
      HasFinitePartE ch.e (fun ε : ℝ => ∫ t in ε..(head.t₀ : ℝ),
        (f.legDerivForm l j).secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity)
        P r L ∧ I.Contains S L :=
  finitePart_start (f.legDerivForm l j) hS st b certD hx l head zr tauS ch htd hI hh01 hh0 htube s hsc hs hdisc


#print axioms CatalanCore.Uniform.Decay.Machine.CurveFun.legDeriv_hasDerivAt
#print axioms CatalanCore.Uniform.Decay.Machine.CurveForm.legDerivForm_hasDerivAt
#print axioms CatalanCore.Uniform.Decay.Machine.chartDeriv?_sound
#print axioms CatalanCore.Uniform.Decay.Machine.startChartDeriv?_sound

end CatalanCore.Uniform.Decay.Machine
