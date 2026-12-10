module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartDeriv
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXDiff

@[expose] public section

/-!# DF05 fp-x: smoothness of curve polynomials in `(x, z, y)`

Every `CurvePoly` evaluation is a polynomial in the real parameters `x`, the base variable `z` and the ordinate
`y` (complex coordinates), hence `C^∞` in `((x, z), y)`; its `y`-slice is complex differentiable with derivative
`(P.pder .y).eval`. This is what the root-differentiability lemma (`hasFDerivWithinAt_of_root`) consumes.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology

section
variable {n : ℕ}

/-- TEMPORARY local copy of `contDiff_cpolyAt` of `Period/LiftX` (lift-x owns it; LiftX does not build at
the moment). To be replaced by the import when LiftX builds. -/
theorem fpx_contDiff_candEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : Type} [Fintype σ]
    (val : E → σ → ℂ) (hval : ∀ i, ContDiff ℝ 1 (fun e => val e i)) (p : CandidatePolynomial σ) :
    ContDiff ℝ 1 (fun e => CandidatePolynomial.eval (Rat.castHom ℂ) (val e) p) := by
  induction p with
  | nil => simpa [CandidatePolynomial.eval] using contDiff_const
  | cons t rest ih =>
    have e : (fun e => CandidatePolynomial.eval (Rat.castHom ℂ) (val e) (t :: rest)) = fun e =>
        (Rat.castHom ℂ t.coeff) * ∏ i, val e i ^ t.powers i +
          CandidatePolynomial.eval (Rat.castHom ℂ) (val e) rest := by
      funext e
      simp [CandidatePolynomial.eval, CandidatePolynomial.evalMonomial]
    rw [e]
    exact (contDiff_const.mul (contDiff_prod fun i _ => (hval i).pow _)).add ih

theorem fpx_contDiff_cpolyAt (c : ClosedFormComplexPolynomial n) :
    ContDiff ℝ 1 (fun q : (Fin n → ℝ) × ℂ => cpolyAt c q.1 q.2) := by
  have hval : ∀ i : CandidateKept n, ContDiff ℝ 1 (fun q : (Fin n → ℝ) × ℂ =>
      (Option.elim i q.2 (fun j => (q.1 j : ℂ)) : ℂ)) := by
    intro i
    cases i with
    | none => exact contDiff_snd
    | some j =>
      have h1 : ContDiff ℝ 1 (fun q : (Fin n → ℝ) × ℂ => q.1 j) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff.comp contDiff_fst
      exact Complex.ofRealCLM.contDiff.comp h1
  unfold cpolyAt
  exact (fpx_contDiff_candEval (fun (q : (Fin n → ℝ) × ℂ) (i : CandidateKept n) => Option.elim i q.2 (fun j => (q.1 j : ℂ))) hval _).add
    (contDiff_const.mul (fpx_contDiff_candEval (fun (q : (Fin n → ℝ) × ℂ) (i : CandidateKept n) => Option.elim i q.2 (fun j => (q.1 j : ℂ))) hval _))

/-- `P` evaluated at `((x, z), y)`. -/
noncomputable def CurvePoly.evalHat (P : CurvePoly n) (q : ((Fin n → ℝ) × ℂ) × ℂ) : ℂ :=
  P.eval q.1.1 q.1.2 q.2

theorem CurvePoly.contDiff_evalHat (P : CurvePoly n) : ContDiff ℝ 1 P.evalHat := by
  unfold CurvePoly.evalHat CurvePoly.eval
  refine ContDiff.sum fun k _ => ?_
  exact ((fpx_contDiff_cpolyAt (P.coeff k)).comp contDiff_fst).mul (contDiff_snd.pow _)

/-- The real derivative of `P.evalHat` in the `y`-direction is multiplication by `P_y`. -/
theorem CurvePoly.fderiv_evalHat_y (P : CurvePoly n) (p : (Fin n → ℝ) × ℂ) (v h : ℂ) :
    fderiv ℝ P.evalHat (p, v) (0, h) = (P.pder .y).eval p.1 p.2 v * h := by
  have hD : HasFDerivAt P.evalHat (fderiv ℝ P.evalHat (p, v)) (p, v) :=
    ((P.contDiff_evalHat.differentiable one_ne_zero) (p, v)).hasFDerivAt
  have hpath : HasFDerivAt (fun y : ℂ => (p, y))
      ((0 : ℂ →L[ℝ] (Fin n → ℝ) × ℂ).prod (ContinuousLinearMap.id ℝ ℂ)) v :=
    (hasFDerivAt_const p v).prodMk (hasFDerivAt_id v)
  have h1 := hD.comp v hpath
  have h2 := ((P.hasDerivAt_eval_y p.1 p.2 v).hasFDerivAt).restrictScalars ℝ
  have h3 : HasFDerivAt (fun y : ℂ => P.evalHat (p, y)) _ v := h1
  have hu := h3.unique h2
  have := congrArg (fun L => L h) hu
  simpa [CurvePoly.evalHat, mul_comm] using this

end

end CatalanCore.Uniform.Decay.Machine
