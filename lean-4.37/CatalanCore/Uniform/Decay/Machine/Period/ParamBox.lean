module

public import CatalanCore.Uniform.Decay.Machine.Eval.Assemble

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# The parameter box and the smoothness of the datum (moved out of `Period/ParamDiff.lean`, unchanged)

`pbox` (the parameter box of a certified parameter vector), its compactness and convexity, and the smoothness in
`(x, s, z, y)` of the closed-form data (`contDiff_cpt`, the leg point and velocity). -/

namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology Set MeasureTheory
open scoped Interval

attribute [local irreducible] CurvePoly.eval

/-! ## Part B: smoothness of the datum in `(x, s, z, y)` -/

section Smooth

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexPolynomial ClosedFormComplexExpr)

variable {n : ℕ} {m : WithTop ℕ∞}

theorem contDiff_coord (j : Fin n) : ContDiff ℝ m (fun x : Fin n → ℝ => x j) :=
  contDiff_pi.1 contDiff_id j

theorem contDiff_candEval (q : CandidatePolynomial (CandidateKept n)) :
    ContDiff ℝ m (fun w : (Fin n → ℝ) × ℂ =>
      CandidatePolynomial.eval (Rat.castHom ℂ)
        (fun i : CandidateKept n => i.elim w.2 (fun j => (w.1 j : ℂ))) q) := by
  induction q with
  | nil => simpa [CandidatePolynomial.eval] using contDiff_const
  | cons t rest ih =>
    simp only [CandidatePolynomial.eval, List.map_cons, List.sum_cons] at ih ⊢
    refine ContDiff.add ?_ ih
    unfold CandidatePolynomial.evalMonomial
    refine contDiff_const.mul (contDiff_prod fun i _ => ?_)
    cases i with
    | none => exact contDiff_snd.pow _
    | some j =>
      exact (Complex.ofRealCLM.contDiff.comp ((contDiff_coord j).comp contDiff_fst)).pow _

theorem contDiff_cpolyAt (p : ClosedFormComplexPolynomial n) :
    ContDiff ℝ m (fun w : (Fin n → ℝ) × ℂ => cpolyAt p w.1 w.2) := by
  unfold cpolyAt
  exact (contDiff_candEval _).add (contDiff_const.mul (contDiff_candEval _))

theorem CurvePoly.contDiff_eval_xzy (P : CurvePoly n) :
    ContDiff ℝ m (fun q : ((Fin n → ℝ) × ℂ) × ℂ => P.eval q.1.1 q.1.2 q.2) := by
  unfold CurvePoly.eval
  refine ContDiff.sum fun k _ => ?_
  exact ((contDiff_cpolyAt (P.coeff k)).comp contDiff_fst).mul (contDiff_snd.pow _)

theorem contDiff_sturmScalarValue (p : SturmScalarExpr n) :
    ContDiff ℝ m (fun x : Fin n → ℝ => sturmScalarValue x p) := by
  induction p with
  | nil => simpa [sturmScalarValue, CandidatePolynomial.eval] using contDiff_const
  | cons t rest ih =>
    have e : (fun x : Fin n → ℝ => sturmScalarValue x (t :: rest)) =
        fun x => (t.coeff : ℝ) * ∏ i, x i ^ t.powers i + sturmScalarValue x rest := by
      funext x
      simp [sturmScalarValue, CandidatePolynomial.eval, CandidatePolynomial.evalMonomial]
    rw [e]
    refine ContDiff.add (contDiff_const.mul (contDiff_prod fun i _ => ?_)) ih
    exact (contDiff_coord i).pow _

theorem contDiff_cpt (e : ClosedFormComplexExpr n) :
    ContDiff ℝ m (fun x : Fin n → ℝ => cpt x e) := by
  have h : (fun x : Fin n → ℝ => cpt x e) =
      fun x => ((sturmScalarValue x e.realPart : ℝ) : ℂ) +
        ((sturmScalarValue x e.imagPart : ℝ) : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [cpt]
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_sturmScalarValue _)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_sturmScalarValue _)).mul contDiff_const)

/-- The leg point and velocity, jointly smooth in `(x, s)`. -/
theorem LegSpec.contDiff_point (l : LegSpec n) :
    ContDiff ℝ m (fun w : (Fin n → ℝ) × ℝ => (l.at w.1).point w.2) := by
  have h1 : ContDiff ℝ m (fun w : (Fin n → ℝ) × ℝ => cpt w.1 l.start) :=
    (contDiff_cpt l.start).comp contDiff_fst
  have h2 : ContDiff ℝ m (fun w : (Fin n → ℝ) × ℝ => cpt w.1 l.finish) :=
    (contDiff_cpt l.finish).comp contDiff_fst
  have h3 : ContDiff ℝ m (fun w : (Fin n → ℝ) × ℝ => ((w.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  unfold Leg.point LegSpec.at
  cases l.shape
  · exact h1.add (h3.mul (h2.sub h1))
  · exact h1.add (h3.mul h2)
  · exact h1.add (h3.mul (h2.sub h1))

theorem LegSpec.contDiff_velocity (l : LegSpec n) :
    ContDiff ℝ m (fun x : Fin n → ℝ => (l.at x).velocity) := by
  unfold Leg.velocity LegSpec.at
  cases l.shape
  · exact (contDiff_cpt l.finish).sub (contDiff_cpt l.start)
  · exact contDiff_cpt l.finish
  · exact (contDiff_cpt l.finish).sub (contDiff_cpt l.start)

end Smooth

end CatalanCore.Uniform.Decay.Machine

namespace CatalanCore.Uniform.Decay.Machine.ParamDiff

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormDifferential ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology Set MeasureTheory

/-- The parameter box of a certified parameter vector (the set the differentiability is taken within). -/
def pbox {n : ℕ} (b : CertifiedParameters n) : Set (Fin n → ℝ) := {x | b.Mem x}

/-- The box is a product of closed intervals, hence compact. -/
theorem pbox_isCompact {n : ℕ} (b : CertifiedParameters n) : IsCompact (pbox b) := by
  have h : pbox b = Set.pi Set.univ (fun j => Set.Icc (((b.boxes j).lo : ℚ) : ℝ) ((b.boxes j).hi : ℚ)) := by
    ext x
    simp only [pbox, Set.mem_setOf_eq, CertifiedParameters.Mem, RatInterval.Contains, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_Icc]
  rw [h]
  exact isCompact_univ_pi fun j => isCompact_Icc

/-- The box is convex. -/
theorem pbox_convex {n : ℕ} (b : CertifiedParameters n) : Convex ℝ (pbox b) := by
  have h : pbox b = Set.pi Set.univ (fun j => Set.Icc (((b.boxes j).lo : ℚ) : ℝ) ((b.boxes j).hi : ℚ)) := by
    ext x
    simp only [pbox, Set.mem_setOf_eq, CertifiedParameters.Mem, RatInterval.Contains, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_Icc]
  rw [h]
  exact convex_pi fun j _ => convex_Icc _ _

/-- A closed-form complex number is smooth in the parameters (moved from `LiftX` Part B, unchanged). -/
theorem contDiff_cpt {n : ℕ} (e : ClosedFormComplexExpr n) :
    ContDiff ℝ 1 (fun x : Fin n → ℝ => cpt x e) := by
  exact _root_.CatalanCore.Uniform.Decay.Machine.contDiff_cpt (m := 1) e

/-- The leg point is jointly smooth in `(x, t)` (moved from `LiftX` Part B). -/
theorem contDiff_leg_point {n : ℕ} (l : LegSpec n) :
    ContDiff ℝ 1 (fun w : (Fin n → ℝ) × ℝ => (l.at w.1).point w.2) := by
  exact l.contDiff_point (m := 1)

/-- The leg velocity is smooth in `x` (moved from `LiftX` Part B). -/
theorem contDiff_leg_velocity {n : ℕ} (l : LegSpec n) :
    ContDiff ℝ 1 (fun x : Fin n → ℝ => (l.at x).velocity) := by
  exact l.contDiff_velocity (m := 1)

end CatalanCore.Uniform.Decay.Machine.ParamDiff
