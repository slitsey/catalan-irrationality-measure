module

public import CatalanCore.Uniform.Decay.Machine.Eval.Assemble
public import CatalanCore.Uniform.Decay.Machine.Period.ParamDiff

@[expose] public section

/-!# DF05 restated: differentiability of the normalization map under an admitted route (PERIOD-SPEC §3.8)

T18 (`normalizationMap_rows_differentiableAt`): the row value is differentiable in `x` on the box when
`routeAdmissible`; proof route §4 / §9.7 (dominated differentiation under the leg integral, the endpoint
terms, the chart formula analytic in `x`). The periodless case needs none of it and is proved in `Period`.
The Krawczyk form (T19, `normalizationMap_hasFDerivWithinAt`) follows row by row.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign

/-- T18 core (the one open analytic statement): the realisation integral of a differential is
differentiable in `x` within the box, for a class whose route is tracked (`trackRealisation`).
Ingredients (PROOF-WAVE "Rulings for T18"): the tube part by dominated differentiation
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) using the x-uniform tube facts (T11, T24) and
`CurveForm.legDerivForm_hasDerivAt`; at the last leg's end the interchange of `d/dx_j` with the Hadamard
finite part (uniform Laurent remainder from the chart files, T9). See NOTES-pw.md "Group A (t18)". -/
theorem realisation_integral_differentiableWithinAt {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (st : Settings) (cls : PeriodClass) (d : ClosedFormDifferential)
    (hroute : (c.trackRealisation st b cls).isSome = true) (hph : phaseCheck c b st cls d = true)
    {x : Fin n → ℝ} (hx : b.Mem x) :
    DifferentiableWithinAt ℝ
      (fun y => (c.realisation y (LegChoice.ofBox c b) cls).integral c.form y d) {y | b.Mem y} x :=
  ParamDiff.realisation_integral_differentiableWithinAt_core b st cls d hroute hph hx

/-- A period term's value is differentiable within the box: the real or imaginary part of the integral,
times a constant. -/
theorem PeriodTerm.value_differentiableWithinAt {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (st : Settings) (t : PeriodTerm)
    (hroute : (c.trackRealisation st b t.pathClass).isSome = true)
    (hph : phaseCheck c b st t.pathClass t.differential = true) {x : Fin n → ℝ} (hx : b.Mem x) :
    DifferentiableWithinAt ℝ (fun y => t.value c (LegChoice.ofBox c b) y) {y | b.Mem y} x := by
  have hI := realisation_integral_differentiableWithinAt c b st t.pathClass t.differential hroute hph hx
  have hpick : ∀ comp : ClosedFormComponent, DifferentiableWithinAt ℝ
      (fun y => componentPick comp
        ((c.realisation y (LegChoice.ofBox c b) t.pathClass).integral c.form y t.differential))
      {y | b.Mem y} x := by
    intro comp
    cases comp
    · exact Complex.reCLM.differentiableAt.comp_differentiableWithinAt x hI
    · exact Complex.imCLM.differentiableAt.comp_differentiableWithinAt x hI
  exact (hpick t.component).const_mul _

/-- A row is differentiable within a set when each period term is and the log arguments are positive. -/
theorem NormalizationRow.differentiableWithinAt_value {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (ch : LegChoice) (r : NormalizationRow n) (s : Set (Fin n → ℝ)) {x : Fin n → ℝ}
    (hper : ∀ t ∈ r.periodTerms, DifferentiableWithinAt ℝ (fun y => t.value c ch y) s x)
    (hl : ∀ l ∈ r.logTerms, 0 < sturmScalarValue x l.2) :
    DifferentiableWithinAt ℝ (fun y => r.value c ch y) s x := by
  have hsum : ∀ L : List PeriodTerm, (∀ t ∈ L, DifferentiableWithinAt ℝ (fun y => t.value c ch y) s x) →
      DifferentiableWithinAt ℝ (fun y => (L.map fun t => t.value c ch y).sum) s x := by
    intro L
    induction L with
    | nil => intro _; simpa using differentiableWithinAt_const (0 : ℝ)
    | cons t rest ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      exact (h t (List.mem_cons_self ..)).add (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
  have h1 := hsum r.periodTerms hper
  have h2 := ((sturmScalarValue_differentiable r.algebraicTerm) x).differentiableWithinAt (s := s)
  have h3 := (logSum_differentiableAt r.logTerms x hl).differentiableWithinAt (s := s)
  have h4 : DifferentiableWithinAt ℝ (fun _ : Fin n → ℝ => (r.piTerm : ℝ) * Real.pi) s x :=
    differentiableWithinAt_const _
  unfold NormalizationRow.value
  exact ((h1.add h2).add h3).add h4

/-- T18: each row is differentiable within the box at every `x` of the box. -/
theorem normalizationMap_rows_differentiableAt {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (st : Settings)
    (hroute : ∀ i, routeAdmissible c b st (c.form.normalization i) = true)
    {x : Fin n → ℝ} (hx : b.Mem x) (i : Fin n) :
    DifferentiableWithinAt ℝ (fun y => (c.form.normalization i).value c (LegChoice.ofBox c b) y)
      {y | b.Mem y} x := by
  have h := hroute i
  simp only [routeAdmissible, Bool.and_eq_true, List.all_eq_true] at h
  refine NormalizationRow.differentiableWithinAt_value c _ _ _ ?_
    (logTermsPositive_sound b _ h.1 hx)
  intro t ht
  exact PeriodTerm.value_differentiableWithinAt c b st t (h.2 t ht).1 (h.2 t ht).2 hx

/-- Differentiability on the box under the box's route. -/
theorem normalizationMap_differentiableAt {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (st : Settings)
    (hroute : ∀ i, routeAdmissible c b st (c.form.normalization i) = true)
    {x : Fin n → ℝ} (hx : b.Mem x) :
    DifferentiableWithinAt ℝ (normalizationMap c (LegChoice.ofBox c b)) {y | b.Mem y} x :=
  differentiableWithinAt_pi.mpr fun i =>
    normalizationMap_rows_differentiableAt c b st hroute hx i

/-- The Krawczyk form: the Jacobian built from `rowPartial` is the derivative within the box. -/
theorem normalizationMap_hasFDerivWithinAt {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (st : Settings)
    (hroute : ∀ i, routeAdmissible c b st (c.form.normalization i) = true)
    {x : Fin n → ℝ} (hx : b.Mem x) :
    HasFDerivWithinAt (normalizationMap c (LegChoice.ofBox c b))
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (normalizationJacobian c (LegChoice.ofBox c b) b x)))
      {y | b.Mem y} x := by
  have hd : HasFDerivWithinAt (normalizationMap c (LegChoice.ofBox c b))
      (ContinuousLinearMap.pi fun i =>
        fderivWithin ℝ (fun y => (c.form.normalization i).value c (LegChoice.ofBox c b) y)
          {y | b.Mem y} x) {y | b.Mem y} x :=
    hasFDerivWithinAt_pi.mpr fun i =>
      ((normalizationMap_rows_differentiableAt c b st hroute hx i)).hasFDerivWithinAt
  convert hd using 1
  ext v i
  have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, ContinuousLinearMap.pi_apply,
    Matrix.mulVec, dotProduct, normalizationJacobian, rowPartial, NormalizationRow.partial]
  conv_rhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

#print axioms CatalanCore.Uniform.Decay.Machine.normalizationMap_rows_differentiableAt
#print axioms CatalanCore.Uniform.Decay.Machine.normalizationMap_hasFDerivWithinAt

end CatalanCore.Uniform.Decay.Machine
