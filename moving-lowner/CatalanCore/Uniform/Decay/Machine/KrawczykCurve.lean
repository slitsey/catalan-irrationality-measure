module

public import CatalanCore.Uniform.Decay.Machine.Krawczyk
public import CatalanCore.Uniform.Decay.Machine.Package

@[expose] public section

/-!# DF03 Part B: the curve binding (restated, PERIOD-SPEC §10.3)

`curveEnclosure` is the `EnclosureEvaluator` of `normalizationMap` of a root's curve, under the one route
`LegChoice.ofBox c so.boxes` of its box, built row by row from `rowEnclosureOf`. It is valid exactly for the
output's own boxes when every row evaluator reported `ok` (which implies `routeAdmissible`). The settings
`st` are an argument: stage one `Settings.ofBits (resultBits + 16)` gives `(J, A)`, stage two
`Settings.ofDesign` the settings of the rows (§10.12.2).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign

variable {Design : Type}

/-- Every row evaluator of a curve reports `ok` on the box (computable). The arc stage of the evaluator (R5,
AUDIT-GRAPH-FINAL-G1 item 2) is a clause of the row evaluators' `ok`, so the arc leaves read it through this one
Boolean. -/
def rowsOk {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n) (st : Settings) : Bool :=
  (List.finRange n).all fun i ↦ (rowEnclosureOf c b st (c.form.normalization i)).ok

/-- Every row evaluator of the curve reports `ok` on the box (computable: a root discharges it by kernel
evaluation). -/
def curveRowsOk (ch : ChartPkg Design) (r : DecayRootInput Design) (so : SolveOutput ch.n)
    (st : Settings) : Bool :=
  rowsOk (r.curve ch so) so.boxes st

theorem curveRowsOk_row {ch : ChartPkg Design} {r : DecayRootInput Design} {so : SolveOutput ch.n}
    {st : Settings} (h : curveRowsOk ch r so st = true) (i : Fin ch.n) :
    (rowEnclosureOf (r.curve ch so) so.boxes st ((r.curve ch so).form.normalization i)).ok = true := by
  simp only [curveRowsOk, rowsOk, List.all_eq_true, List.mem_finRange, true_implies] at h
  exact h i

/-- The enclosure evaluator of `normalizationMap` of the root's curve under the route of its box. -/
noncomputable def curveEnclosure (ch : ChartPkg Design) (r : DecayRootInput Design)
    (so : SolveOutput ch.n) (st : Settings) : EnclosureEvaluator ch.n where
  F := normalizationMap (r.curve ch so) (LegChoice.ofBox (r.curve ch so) so.boxes)
  D := fun x ↦ LinearMap.toContinuousLinearMap
    (Matrix.toLin' (normalizationJacobian (r.curve ch so) (LegChoice.ofBox (r.curve ch so) so.boxes)
      so.boxes x))
  Valid := fun boxes ↦ boxes = so.boxes.boxes ∧ curveRowsOk ch r so st = true
  residualAt := fun _ i ↦
    (rowEnclosureOf (r.curve ch so) so.boxes st ((r.curve ch so).form.normalization i)).value
  jacobianOver := fun _ i j ↦
    ((rowEnclosureOf (r.curve ch so) so.boxes st ((r.curve ch so).form.normalization i)).partials j)
  residual_sound := by
    rintro boxes ⟨rfl, hok⟩ hcen i
    exact (rowEnclosureOf_sound (r.curve ch so) so.boxes st _ (curveRowsOk_row hok i) hcen).1
  jacobian_sound := by
    rintro boxes ⟨rfl, hok⟩ x hx i j
    have h := (rowEnclosureOf_sound (r.curve ch so) so.boxes st _ (curveRowsOk_row hok i) hx).2 j
    simpa [normalizationJacobian, rowPartial, Matrix.mulVec_single] using h

/-- A solve output whose curve checks, whose row evaluators are all `ok`, and whose generated Krawczyk
certificate checks, has a unique solution of the square normalization system in its boxes (T53 restated:
no solve hypothesis; the output is any checked `so`). -/
theorem curve_parameters_unique (ch : ChartPkg Design) (r : DecayRootInput Design)
    (so : SolveOutput ch.n) (st : Settings)
    (hok : curveRowsOk ch r so st = true)
    (hkrawczyk : krawczykCheck (krawczykOfBoxes (curveEnclosure ch r so st) so.boxes.boxes) = true) :
    ∃! x : Fin ch.n → ℝ, so.boxes.Mem x ∧
      normalizationMap (r.curve ch so) (LegChoice.ofBox (r.curve ch so) so.boxes) x = 0 := by
  have hroute : ∀ i, routeAdmissible (r.curve ch so) so.boxes st
      ((r.curve ch so).form.normalization i) = true :=
    fun i ↦ rowEnclosureOf_ok_route _ _ _ _ (curveRowsOk_row hok i)
  exact CertifiedParameters.krawczyk_sound (curveEnclosure ch r so st) so.boxes ⟨rfl, hok⟩
    hkrawczyk fun x hx ↦ normalizationMap_hasFDerivWithinAt _ _ st hroute hx

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.curve_parameters_unique
#print axioms CatalanCore.Uniform.Decay.Machine.curveEnclosure
