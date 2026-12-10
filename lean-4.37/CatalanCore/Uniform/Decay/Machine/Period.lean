module

public import CatalanCore.Uniform.Decay.Machine.Period.Legs
public import CatalanCore.Uniform.Decay.Machine.Hadamard

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 restated: realisation, values, rows (PERIOD-SPEC §3.8, §9.4)

The semantic layer (no evaluator). A period value is DEFINED: the integral, along the unique lift of the
period class's legs, of the differential, the last leg as a Hadamard finite part. Computed admissibility,
enclosures and the differentiability theorems that use them are in `Eval/Assemble` and `Period/Diff`.
Removed: `CoordinateRationalFunction.value`, `CurveModel.baseValue`, `secondDerivativeAt`, `complexPolyRoots`,
`IsRankedRoot`, `leadingTermAtPlace`, `GermSelector.Matches`, `placeCoords`, `LocallyInjectiveAt`,
`phaseDerivativeAt` (all archived).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexPolynomial ClosedFormDifferential ClosedFormComponent ClosedFormEndpoint)
open MeasureTheory Filter

/-- A complex polynomial of the abscissa at the complex point `z` (bridge lemma name kept). -/
noncomputable def complexPolyEval {n : ℕ} (p : ClosedFormComplexPolynomial n)
    (x : Fin n → ℝ) (z : ℂ) : ℂ := cpolyAt p x z

/-! ## Finite parts: existence, uniqueness, sums

The start of the first leg is truncated in the cut-off variable `ε`, exactly as the end of the last leg is
(ruling 2, 6 Dec). The constants `F'(start)`, `F(start)` are the FINITE PARTS at `0⁺` of `F'` and `F` along the
first leg (`t = ε` is the cut-off variable); at a regular start they are the limits. -/

/-- `L` is the finite part of `I` (in some ramification): the finite part of `I` exists and equals `L`. -/
def HasFinitePartAt (I : ℝ → ℂ) (L : ℂ) : Prop :=
  ∃ (e : ℕ) (P : Polynomial ℂ) (r : ℂ), 0 < e ∧ HasFinitePartE e I P r L

theorem HasFinitePartAt.of_tendsto {I : ℝ → ℂ} {L : ℂ}
    (h : Tendsto I (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) : HasFinitePartAt I L :=
  ⟨1, 0, 0, one_pos, by simp, by simpa using h⟩

theorem HasFinitePartAt.finitePart_eq {I : ℝ → ℂ} {L : ℂ} (h : HasFinitePartAt I L) :
    finitePart I = L := by
  obtain ⟨e, P, r, he, h⟩ := h
  exact finitePart_eqE he h

theorem HasFinitePartAt.unique {I : ℝ → ℂ} {L₁ L₂ : ℂ} (h1 : HasFinitePartAt I L₁)
    (h2 : HasFinitePartAt I L₂) : L₁ = L₂ :=
  h1.finitePart_eq.symm.trans h2.finitePart_eq

/-- A function with a limit at `0⁺` added: the finite part moves by the limit. -/
theorem HasFinitePartAt.add_tendsto {I J : ℝ → ℂ} {L c : ℂ} (h : HasFinitePartAt I L)
    (hJ : Tendsto J (nhdsWithin 0 (Set.Ioi 0)) (nhds c)) :
    HasFinitePartAt (fun ε => I ε + J ε) (L + c) := by
  obtain ⟨e, P, r, he, h1, h2⟩ := h
  refine ⟨e, P, r, he, h1, ?_⟩
  refine (h2.add hJ).congr (fun ε => ?_)
  ring

theorem HasFinitePartAt.congr {I J : ℝ → ℂ} {L : ℂ}
    (h : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), I ε = J ε) (hI : HasFinitePartAt I L) :
    HasFinitePartAt J L := by
  obtain ⟨e, P, r, he, h1, h2⟩ := hI
  refine ⟨e, P, r, he, h1, h2.congr' ?_⟩
  filter_upwards [h] with ε hε
  rw [hε]

/-- Multiplying the ramification (`P(1/ε^(1/e))` as a polynomial in `1/ε^(1/(em))`). -/
theorem HasFinitePartE.mul_ram {e : ℕ} (he : 0 < e) {m : ℕ} (hm : 0 < m) {I : ℝ → ℂ}
    {P : Polynomial ℂ} {r L : ℂ} (h : HasFinitePartE e I P r L) :
    HasFinitePartE (e * m) I (Polynomial.expand ℂ m P) r L := by
  refine ⟨by simpa [Polynomial.coeff_expand hm] using h.1, ?_⟩
  refine h.2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  have hem : ((e : ℝ)) ≠ 0 := by exact_mod_cast he.ne'
  have hmm : ((m : ℝ)) ≠ 0 := by exact_mod_cast hm.ne'
  have hexp : (((e * m : ℕ) : ℝ))⁻¹ * (m : ℝ) = ((e : ℝ))⁻¹ := by
    push_cast; field_simp
  have key : (((ε ^ (((e * m : ℕ) : ℝ))⁻¹)⁻¹ : ℝ) : ℂ) ^ m = (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hε'.le, hexp]
  rw [Polynomial.expand_eval, key]

/-- Finite parts add, in the SAME cut-off variable (different ramifications are brought to a common one). -/
theorem HasFinitePartAt.add {I₁ I₂ : ℝ → ℂ} {L₁ L₂ : ℂ} (h1 : HasFinitePartAt I₁ L₁)
    (h2 : HasFinitePartAt I₂ L₂) : HasFinitePartAt (fun ε => I₁ ε + I₂ ε) (L₁ + L₂) := by
  obtain ⟨e₁, P₁, r₁, he₁, a⟩ := h1
  obtain ⟨e₂, P₂, r₂, he₂, b⟩ := h2
  have a' := a.mul_ram he₁ he₂
  have b' := b.mul_ram he₂ he₁
  rw [mul_comm e₂ e₁] at b'
  refine ⟨e₁ * e₂, Polynomial.expand ℂ e₂ P₁ + Polynomial.expand ℂ e₁ P₂, r₁ + r₂,
    Nat.mul_pos he₁ he₂, ?_, ?_⟩
  · rw [Polynomial.coeff_add, a'.1, b'.1, add_zero]
  · refine (a'.2.add b'.2).congr (fun ε => ?_)
    simp only [Polynomial.eval_add]
    ring

/-- Functions that agree up to a constant have finite parts that differ by it. -/
theorem eq_of_hasFinitePartAt_of_eventually_add {u v : ℝ → ℂ} {a b c : ℂ}
    (hu : HasFinitePartAt u a) (hv : HasFinitePartAt v b)
    (h : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), u ε = v ε + c) : a = b + c := by
  have h1 : HasFinitePartAt (fun ε => v ε + c) (b + c) := hv.add_tendsto tendsto_const_nhds
  have h2 : HasFinitePartAt (fun ε => v ε + c) a := hu.congr h
  exact h2.unique h1

/-- The finite part depends only on the values at `ε > 0`. -/
theorem finitePart_congr_pos {I J : ℝ → ℂ} (h : ∀ ε : ℝ, 0 < ε → I ε = J ε) :
    finitePart I = finitePart J := by
  have key : ∀ e P r L, HasFinitePartE e I P r L ↔ HasFinitePartE e J P r L := by
    intro e P r L
    unfold HasFinitePartE
    refine and_congr_right fun _ => Filter.tendsto_congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [h ε hε]
  unfold finitePart
  simp only [key]

/-- A realisation (D113): the unscored start-route prefix, then the class's legs, each with its lift. -/
structure Realisation where
  pieces : List (Leg × SheetLift)
  prefixLen : ℕ

instance : Inhabited Realisation := ⟨⟨[], 0⟩⟩

def Realisation.scored (R : Realisation) : List (Leg × SheetLift) := R.pieces.drop R.prefixLen

/-- Limits of a sheet at the start of its leg. -/
def SheetLift.StartLim (s : SheetLift) (y a b : ℂ) : Prop :=
  Tendsto s.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y) ∧ Tendsto s.value (nhdsWithin 0 (Set.Ioi 0)) (nhds a) ∧
    Tendsto s.phase (nhdsWithin 0 (Set.Ioi 0)) (nhds b)

/-- The start data of a sheet in the cut-off variable (`t = ε`): the root has the limit `y`, and `F'` and `F`
have the finite parts `a`, `b` at `0⁺` (the start is truncated as the end is; at a regular start these are
the limits, `StartLim.toFP`). -/
def SheetLift.StartFP (s : SheetLift) (y a b : ℂ) : Prop :=
  Tendsto s.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y) ∧ HasFinitePartAt s.value a ∧ HasFinitePartAt s.phase b

theorem SheetLift.StartLim.toFP {s : SheetLift} {y a b : ℂ} (h : s.StartLim y a b) : s.StartFP y a b :=
  ⟨h.1, HasFinitePartAt.of_tendsto h.2.1, HasFinitePartAt.of_tendsto h.2.2⟩

/-- The sign of a side: upper `1`, lower `-1` (the record's `sideSign`). -/
def Side.sign : Side → ℝ
  | .upper => 1
  | .lower => -1

/-- The direction in which the increment of `F'` leaves the start constant (SIDE.md 2.3): upward from a start whose
`F'` is real (a soft edge against a void), downward from the top (`F' = iπ`, a soft edge against a saturated block). -/
noncomputable def IntrinsicSolvedCurveData.entrySign {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) : ℝ :=
  if (c.startFprime x).im = 0 then 1 else -1

/-- The side clause of a start: the increment of `F'` along the lift enters the side's half-plane,
`0 < ε σ Im (F'(t) - F'(start))` for small `t > 0` (`ε` the entry direction, `σ` the sign of the marking's side). -/
def SheetLift.StartSide (s : SheetLift) (a : ℂ) (ε σ : ℝ) : Prop :=
  ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε * σ * (s.value t - a).im

/-- The agreement of two pieces. -/
def PieceAgree (p q : Leg × SheetLift) : Prop :=
  p.1 = q.1 ∧ ∀ t ∈ p.1.interior, p.2.y t = q.2.y t ∧ p.2.value t = q.2.value t ∧ p.2.phase t = q.2.phase t

/-- The link between consecutive pieces: `y`, `F'` and `F` have limits that agree across the corner. -/
def LinkOK (pq : (Leg × SheetLift) × (Leg × SheetLift)) : Prop :=
  ∃ y a b : ℂ, Tendsto pq.1.2.y (nhdsWithin 1 (Set.Iio 1)) (nhds y) ∧
    Tendsto pq.2.2.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y) ∧
    Tendsto pq.1.2.value (nhdsWithin 1 (Set.Iio 1)) (nhds a) ∧
    Tendsto pq.2.2.value (nhdsWithin 0 (Set.Ioi 0)) (nhds a) ∧
    Tendsto pq.1.2.phase (nhdsWithin 1 (Set.Iio 1)) (nhds b) ∧
    Tendsto pq.2.2.phase (nhdsWithin 0 (Set.Ioi 0)) (nhds b)

/-- `R` realises the class `cls` under the route `ch` (D113): the generated legs (start route, then the
class legs), a lift on each, linked, the first starting at the start place's selector root with
`F'(start)`, `F(start)` the form's constants. -/
def IntrinsicSolvedCurveData.IsRealisation {n : ℕ} (c : IntrinsicSolvedCurveData n) (x : Fin n → ℝ)
    (ch : LegChoice) (cls : PeriodClass) (R : Realisation) : Prop :=
  R.pieces.map Prod.fst = (c.startRoute cls).map (·.at x) ++ c.legs x ch cls ∧
  R.prefixLen = (c.startRoute cls).length ∧
  (∀ p ∈ R.pieces, c.form.LiftAdmissible x p.1 p.2) ∧
  (∀ pq ∈ R.pieces.zip R.pieces.tail, LinkOK pq) ∧
  (∀ p, R.pieces.head? = some p →
    ∃ y₀ z₀, c.baseAt x c.marking.startPlace = some z₀ ∧
      (∃ sel, c.placeSelector c.marking.startPlace = some sel ∧ sel.IsRootAt c.form.poly x z₀ y₀) ∧
      p.2.StartFP y₀ (c.startFprime x) (c.startF x) ∧
      ((c.form.poly.pder .y).eval x (p.1.point 0) y₀ = 0 →
        p.2.StartSide (c.startFprime x) (c.entrySign x) c.marking.side.sign))

/-- The realisation (by choice; unique when it exists, `realisation_unique`). -/
noncomputable def IntrinsicSolvedCurveData.realisation {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) (ch : LegChoice) (cls : PeriodClass) : Realisation :=
  Classical.epsilon (c.IsRealisation x ch cls)

/-- A route is regular at `x` for the class when a realisation exists (provable from the computed route
check: T30). -/
def IntrinsicSolvedCurveData.Regular {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) (ch : LegChoice) (cls : PeriodClass) : Prop :=
  ∃ R, c.IsRealisation x ch cls R

/-- Functions with zero derivative on `(0, δ)` and limit `0` at `0⁺` vanish there. -/
theorem eq_zero_of_hasDerivAt_zero_of_tendsto {g : ℝ → ℂ} {δ : ℝ}
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) δ, HasDerivAt g 0 t)
    (hlim : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) : ∀ t ∈ Set.Ioo (0 : ℝ) δ, g t = 0 := by
  intro t ht
  have hconst : ∀ s ∈ Set.Ioo (0 : ℝ) δ, g s = g t := fun s hs =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) hs ht
  have hδ : (0 : ℝ) < δ := ht.1.trans ht.2
  have hev : g =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => g t := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    exact hconst s hs
  exact tendsto_const_nhds_iff.mp (hlim.congr' hev)

theorem Leg.eventually_interior (l : Leg) : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ l.interior := by
  rcases hs : l.shape with _ | _ | _ <;> simp only [Leg.interior, hs]
  · exact Ioo_mem_nhdsGT zero_lt_one
  · exact self_mem_nhdsWithin
  · exact Ioo_mem_nhdsGT zero_lt_one

/-- Two admissible lifts of a leg with the same limits at the start (a simple root) agree. -/
theorem CurveForm.lift_unique_of_limits {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg)
    (s₁ s₂ : SheetLift) (h₁ : f.LiftAdmissible x l s₁) (h₂ : f.LiftAdmissible x l s₂) {y0 a b : ℂ}
    (hsimple : (f.poly.pder .y).eval x (l.point 0) y0 ≠ 0)
    (hy₁ : Tendsto s₁.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y0))
    (hy₂ : Tendsto s₂.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y0))
    (ha₁ : Tendsto s₁.value (nhdsWithin 0 (Set.Ioi 0)) (nhds a))
    (ha₂ : Tendsto s₂.value (nhdsWithin 0 (Set.Ioi 0)) (nhds a))
    (hb₁ : Tendsto s₁.phase (nhdsWithin 0 (Set.Ioi 0)) (nhds b))
    (hb₂ : Tendsto s₂.phase (nhdsWithin 0 (Set.Ioi 0)) (nhds b)) :
    ∀ t ∈ l.interior, s₁.y t = s₂.y t ∧ s₁.value t = s₂.value t ∧ s₁.phase t = s₂.phase t := by
  obtain ⟨c₁, k₁, d₁, p₁⟩ := id h₁
  obtain ⟨c₂, k₂, d₂, p₂⟩ := id h₂
  obtain ⟨U, hU, hinj⟩ := f.poly.locallyInjective_aux x (l.point 0) y0 hsimple
  have hpt : Tendsto (fun t => l.point t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (l.point 0)) :=
    (l.continuous_point.tendsto 0).mono_left nhdsWithin_le_nhds
  have e1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (l.point t, s₁.y t) ∈ U :=
    (hpt.prodMk_nhds hy₁).eventually hU
  have e2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (l.point t, s₂.y t) ∈ U :=
    (hpt.prodMk_nhds hy₂).eventually hU
  have hall := e1.and (e2.and l.eventually_interior)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  have hδ0 : (0 : ℝ) < δ := hδ
  have hyJ : ∀ t ∈ Set.Ioo (0 : ℝ) δ, s₁.y t = s₂.y t := fun t ht => by
    obtain ⟨u1, u2, ti⟩ := hsub ht
    exact hinj _ _ _ u1 u2 (k₁ t ti).1 (k₂ t ti).1
  have hvJ : ∀ t ∈ Set.Ioo (0 : ℝ) δ, s₁.value t = s₂.value t := by
    have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) δ, HasDerivAt (fun u => s₁.value u - s₂.value u) 0 t :=
      fun t ht => by
        have ti := (hsub ht).2.2
        exact ((d₁ t ti).sub (d₂ t ti)).congr_deriv (by rw [hyJ t ht, sub_self])
    have := eq_zero_of_hasDerivAt_zero_of_tendsto hdiff (by simpa using ha₁.sub ha₂)
    exact fun t ht => sub_eq_zero.mp (this t ht)
  have hpJ : ∀ t ∈ Set.Ioo (0 : ℝ) δ, s₁.phase t = s₂.phase t := by
    have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) δ, HasDerivAt (fun u => s₁.phase u - s₂.phase u) 0 t :=
      fun t ht => by
        have ti := (hsub ht).2.2
        exact ((p₁ t ti).sub (p₂ t ti)).congr_deriv (by rw [hvJ t ht, sub_self])
    have := eq_zero_of_hasDerivAt_zero_of_tendsto hdiff (by simpa using hb₁.sub hb₂)
    exact fun t ht => sub_eq_zero.mp (this t ht)
  have hmid : δ / 2 ∈ Set.Ioo (0 : ℝ) δ := ⟨half_pos hδ0, half_lt_self hδ0⟩
  exact f.lift_unique x l s₁ s₂ h₁ h₂ (hsub hmid).2.2 (hyJ _ hmid) (hvJ _ hmid) (hpJ _ hmid)

/-- Two continuous roots of a leg that agree at one interior point agree on the interior (every interior point
is a simple root, so the agreement set is open; it is closed by continuity). -/
theorem CurveForm.lift_y_unique {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg)
    (s₁ s₂ : SheetLift) (h₁ : f.LiftAdmissible x l s₁) (h₂ : f.LiftAdmissible x l s₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ l.interior) (hy : s₁.y t₀ = s₂.y t₀) :
    ∀ t ∈ l.interior, s₁.y t = s₂.y t := by
  obtain ⟨c₁, k₁, d₁, p₁⟩ := h₁
  obtain ⟨c₂, k₂, d₂, p₂⟩ := h₂
  have : PreconnectedSpace l.interior :=
    isPreconnected_iff_preconnectedSpace.mp l.isPreconnected_interior
  let g₁ : l.interior → ℂ := fun t => s₁.y t
  let g₂ : l.interior → ℂ := fun t => s₂.y t
  have hg₁ : Continuous g₁ := continuousOn_iff_continuous_domRestrict.mp c₁
  have hg₂ : Continuous g₂ := continuousOn_iff_continuous_domRestrict.mp c₂
  let S : Set l.interior := {t | g₁ t = g₂ t}
  have hclosed : IsClosed S := isClosed_eq hg₁ hg₂
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨U, hU, hinj⟩ := f.poly.locallyInjective_of_dy x (l.point t) (s₁.y t) (k₁ t t.2).1
      (k₁ t t.2).2.1
    have hc : Continuous fun u : l.interior => ((l.point (u : ℝ), g₁ u) : ℂ × ℂ) :=
      (l.continuous_point.comp continuous_subtypeVal).prodMk hg₁
    have hc2 : Continuous fun u : l.interior => ((l.point (u : ℝ), g₂ u) : ℂ × ℂ) :=
      (l.continuous_point.comp continuous_subtypeVal).prodMk hg₂
    have e1 : ∀ᶠ u : l.interior in nhds t, ((l.point (u : ℝ), g₁ u) : ℂ × ℂ) ∈ U :=
      hc.continuousAt.eventually_mem hU
    have e2 : ∀ᶠ u : l.interior in nhds t, ((l.point (u : ℝ), g₂ u) : ℂ × ℂ) ∈ U :=
      hc2.continuousAt.eventually_mem (by
        have h2 : s₂.y t = s₁.y t := ht.symm
        show U ∈ nhds (l.point (t : ℝ), s₂.y t)
        rw [h2]; exact hU)
    filter_upwards [e1, e2] with u hu1 hu2
    exact hinj _ _ _ hu1 hu2 (k₁ u u.2).1 (k₂ u u.2).1
  have huniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨t₀, ht₀⟩, hy⟩
  intro t ht
  have : (⟨t, ht⟩ : l.interior) ∈ S := by rw [huniv]; trivial
  exact this

/-- Functions with the same derivative on the interior of a leg differ by a constant there. -/
theorem Leg.sub_eq_of_hasDerivAt {l : Leg} {f g d : ℝ → ℂ}
    (hf : ∀ t ∈ l.interior, HasDerivAt f (d t) t) (hg : ∀ t ∈ l.interior, HasDerivAt g (d t) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ l.interior) : ∀ t ∈ l.interior, f t - g t = f t₀ - g t₀ := by
  have hh : ∀ t ∈ l.interior, HasDerivAt (fun u => f u - g u) 0 t := fun t ht => by
    have h := (hf t ht).sub (hg t ht)
    rw [sub_self] at h
    exact h
  have hdiff : DifferentiableOn ℝ (fun u => f u - g u) l.interior := fun t ht =>
    (hh t ht).differentiableAt.differentiableWithinAt
  intro t ht
  exact l.isOpen_interior.is_const_of_deriv_eq_zero l.isPreconnected_interior hdiff
    (fun s hs => (hh s hs).deriv) ht ht₀

/-- Two admissible lifts of a leg whose roots meet at one interior point and whose `F'` and `F` have the same
finite parts at the start agree. The finite part is taken in the cut-off variable, so this is the uniqueness at
a start where `F'`, `F` need not converge (a log place) and where `P_y` may vanish (a branch point: the sheet
is pinned by the meeting point, `CurveForm.SheetAtStart`). -/
theorem CurveForm.lift_unique_of_sheet {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg)
    (s₁ s₂ : SheetLift) (h₁ : f.LiftAdmissible x l s₁) (h₂ : f.LiftAdmissible x l s₂) {a b : ℂ}
    (ha₁ : HasFinitePartAt s₁.value a) (ha₂ : HasFinitePartAt s₂.value a)
    (hb₁ : HasFinitePartAt s₁.phase b) (hb₂ : HasFinitePartAt s₂.phase b)
    (hy : ∃ t ∈ l.interior, s₁.y t = s₂.y t) :
    ∀ t ∈ l.interior, s₁.y t = s₂.y t ∧ s₁.value t = s₂.value t ∧ s₁.phase t = s₂.phase t := by
  obtain ⟨t₀, ht₀, hy₀⟩ := hy
  have hY := f.lift_y_unique x l s₁ s₂ h₁ h₂ ht₀ hy₀
  obtain ⟨c₁, k₁, d₁, p₁⟩ := h₁
  obtain ⟨c₂, k₂, d₂, p₂⟩ := h₂
  have hvc := Leg.sub_eq_of_hasDerivAt (l := l) (d := fun t => f.secondDerivative.value x (l.point t) (s₁.y t) *
      l.velocity) d₁ (fun t ht => by have := d₂ t ht; rwa [← hY t ht] at this) ht₀
  have hval : ∀ t ∈ l.interior, s₁.value t = s₂.value t := by
    have hc0 : s₁.value t₀ - s₂.value t₀ = 0 := by
      have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          s₁.value ε = s₂.value ε + (s₁.value t₀ - s₂.value t₀) := by
        filter_upwards [l.eventually_interior] with ε hε
        have := hvc ε hε
        linear_combination this
      have := eq_of_hasFinitePartAt_of_eventually_add ha₁ ha₂ hev
      linear_combination -this
    intro t ht
    have := hvc t ht
    rw [hc0] at this
    linear_combination this
  have hpc := Leg.sub_eq_of_hasDerivAt (l := l) (d := fun t => s₁.value t * l.velocity) p₁
    (fun t ht => by have := p₂ t ht; rwa [← hval t ht] at this) ht₀
  have hph : ∀ t ∈ l.interior, s₁.phase t = s₂.phase t := by
    have hc0 : s₁.phase t₀ - s₂.phase t₀ = 0 := by
      have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          s₁.phase ε = s₂.phase ε + (s₁.phase t₀ - s₂.phase t₀) := by
        filter_upwards [l.eventually_interior] with ε hε
        have := hpc ε hε
        linear_combination this
      have := eq_of_hasFinitePartAt_of_eventually_add hb₁ hb₂ hev
      linear_combination -this
    intro t ht
    have := hpc t ht
    rw [hc0] at this
    linear_combination this
  exact fun t ht => ⟨hY t ht, hval t ht, hph t ht⟩

/-- The sheet of a leg at its start is determined by the limit point `y₀` of the root: any two admissible lifts
of the leg whose roots tend to `y₀` (and that satisfy the start clause `A`) meet at an interior point. With the
trivial clause this holds at a simple root (`P_y ≠ 0`, `sheetAtStart_of_simple`) and at a branch point or at
infinity exactly when the start chart's branch through `(z(0), y₀)` is unique on the open segment; at a branch
point the clause `A` is the side clause (`SheetLift.StartSide`, the finite part of `F'`). -/
def CurveForm.SheetAtStart {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) (y₀ : ℂ)
    (A : SheetLift → Prop := fun _ => True) : Prop :=
  ∀ s₁ s₂ : SheetLift, f.LiftAdmissible x l s₁ → f.LiftAdmissible x l s₂ →
    Tendsto s₁.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) → Tendsto s₂.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) →
    A s₁ → A s₂ → ∃ t ∈ l.interior, s₁.y t = s₂.y t

theorem CurveForm.sheetAtStart_of_simple {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) {y0 : ℂ}
    (hsimple : (f.poly.pder .y).eval x (l.point 0) y0 ≠ 0) (A : SheetLift → Prop := fun _ => True) :
    f.SheetAtStart x l y0 A := by
  intro s₁ s₂ h₁ h₂ hy₁ hy₂ _ _
  obtain ⟨c₁, k₁, d₁, p₁⟩ := id h₁
  obtain ⟨c₂, k₂, d₂, p₂⟩ := id h₂
  obtain ⟨U, hU, hinj⟩ := f.poly.locallyInjective_aux x (l.point 0) y0 hsimple
  have hpt : Tendsto (fun t => l.point t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (l.point 0)) :=
    (l.continuous_point.tendsto 0).mono_left nhdsWithin_le_nhds
  have e1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (l.point t, s₁.y t) ∈ U :=
    (hpt.prodMk_nhds hy₁).eventually hU
  have e2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (l.point t, s₂.y t) ∈ U :=
    (hpt.prodMk_nhds hy₂).eventually hU
  have hall := e1.and (e2.and l.eventually_interior)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  have hδ0 : (0 : ℝ) < δ := hδ
  have hmid : δ / 2 ∈ Set.Ioo (0 : ℝ) δ := ⟨half_pos hδ0, half_lt_self hδ0⟩
  obtain ⟨u1, u2, ti⟩ := hsub hmid
  exact ⟨δ / 2, ti, hinj _ _ _ u1 u2 (k₁ _ ti).1 (k₂ _ ti).1⟩

/-- Two chains of lifts of the same legs, linked at the corners, agree when the sheet at the start of each piece is
determined by the limit of its root and the first pieces start from the same finite parts. At the first piece the
sheet is determined under the start clause `A` (the side clause at a branch point), which the start data supply
for both chains (`hinit`); at every later piece it is determined by the limit of the root alone. -/
theorem chain_agree {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (A : Leg → ℂ → SheetLift → Prop) :
    ∀ (L₁ L₂ : List (Leg × SheetLift)), L₁.map Prod.fst = L₂.map Prod.fst →
      (∀ p ∈ L₁, f.LiftAdmissible x p.1 p.2) → (∀ p ∈ L₂, f.LiftAdmissible x p.1 p.2) →
      (∀ p, L₁.head? = some p → ∀ y0, Tendsto p.2.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y0) →
        f.SheetAtStart x p.1 y0 (A p.1 y0)) →
      (∀ p ∈ L₁.tail, ∀ y0, Tendsto p.2.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y0) →
        f.SheetAtStart x p.1 y0) →
      (∀ pq ∈ L₁.zip L₁.tail, LinkOK pq) → (∀ pq ∈ L₂.zip L₂.tail, LinkOK pq) →
      (∀ p q, L₁.head? = some p → L₂.head? = some q →
        ∃ y a b, p.2.StartFP y a b ∧ q.2.StartFP y a b ∧ A p.1 y p.2 ∧ A p.1 y q.2) →
      List.Forall₂ PieceAgree L₁ L₂
  | [], [], _, _, _, _, _, _, _, _ => List.Forall₂.nil
  | [], _ :: _, h, _, _, _, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _, _, _ => by simp at h
  | p :: r, q :: r', hm, ha1, ha2, hs0, hs, hl1, hl2, hinit => by
    have hm' : p.1 = q.1 ∧ r.map Prod.fst = r'.map Prod.fst := by simpa using hm
    have hpq : p.1 = q.1 := hm'.1
    obtain ⟨y, a, b, ⟨hp1, hp2, hp3⟩, ⟨hq1, hq2, hq3⟩, hAp, hAq⟩ := hinit p q rfl rfl
    have hadm1 := ha1 p (List.mem_cons_self ..)
    have hadm2 : f.LiftAdmissible x p.1 q.2 := by rw [hpq]; exact ha2 q (List.mem_cons_self ..)
    have hagree : PieceAgree p q :=
      ⟨hpq, f.lift_unique_of_sheet x p.1 p.2 q.2 hadm1 hadm2 hp2 hq2 hp3 hq3
        ((hs0 p rfl y hp1) p.2 q.2 hadm1 hadm2 hp1 hq1 hAp hAq)⟩
    refine List.Forall₂.cons hagree (chain_agree f x (fun _ _ _ => True) r r' ?_
      (fun p' hp' => ha1 p' (List.mem_cons_of_mem _ hp'))
      (fun p' hp' => ha2 p' (List.mem_cons_of_mem _ hp'))
      (fun p' hp' y0 hy0 => hs p' (by simpa using List.mem_of_mem_head? hp') y0 hy0)
      (fun p' hp' => hs p' (by simpa using List.mem_of_mem_tail hp'))
      ?_ ?_ ?_)
    · exact hm'.2
    · cases r with
      | nil => simp
      | cons p' t => exact fun pq hpq' => hl1 pq (by simp [List.zip_cons_cons] at hpq' ⊢; exact Or.inr hpq')
    · cases r' with
      | nil => simp
      | cons q' t => exact fun pq hpq' => hl2 pq (by simp [List.zip_cons_cons] at hpq' ⊢; exact Or.inr hpq')
    · intro p' q' hp' hq'
      cases r with
      | nil => simp at hp'
      | cons p'' t =>
        cases r' with
        | nil => simp at hq'
        | cons q'' t' =>
          have hp'' : p'' = p' := by simpa using hp'
          have hq'' : q'' = q' := by simpa using hq'
          subst hp'' hq''
          obtain ⟨y₁, a₁, b₁, ty1, ty1', ta1, ta1', tb1, tb1'⟩ :=
            hl1 (p, p'') (by simp)
          obtain ⟨y₂, a₂, b₂, ty2, ty2', ta2, ta2', tb2, tb2'⟩ :=
            hl2 (q, q'') (by simp)
          have ey : y₁ = y₂ := p.1.limit_eq_of_interior_eq (fun t ht => (hagree.2 t ht).1) ty1 ty2
          have ea : a₁ = a₂ := p.1.limit_eq_of_interior_eq (fun t ht => (hagree.2 t ht).2.1) ta1 ta2
          have eb : b₁ = b₂ := p.1.limit_eq_of_interior_eq (fun t ht => (hagree.2 t ht).2.2) tb1 tb2
          subst ey ea eb
          exact ⟨y₁, a₁, b₁, SheetLift.StartLim.toFP ⟨ty1', ta1', tb1'⟩,
            SheetLift.StartLim.toFP ⟨ty2', ta2', tb2'⟩, trivial, trivial⟩

/-- The start selector determines its root: any two roots it selects at the start base point agree. -/
def IntrinsicSolvedCurveData.StartRootUnique {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) : Prop :=
  ∀ (z₀ y₁ y₂ : ℂ) (sel : PlaceSelector n),
    c.baseAt x c.marking.startPlace = some z₀ → c.placeSelector c.marking.startPlace = some sel →
    sel.IsRootAt c.form.poly x z₀ y₁ → sel.IsRootAt c.form.poly x z₀ y₂ → y₁ = y₂

/-- Uniqueness of the realisation, given that the sheet at the start of every piece is determined by the limit
of its root (`CurveForm.SheetAtStart`: at a simple root by `P_y ≠ 0`; at a singular start, a branch point or
infinity, by the start chart's unique branch on the open segment) and that the start selector determines its
root. The start's `F'`, `F` constants are finite parts (`StartFP`), so a log place is an admissible start. At the
first piece the sheet is determined under the start clause of `IsRealisation`: the finite part of `F'` is the
start constant and, at a root with `P_y = 0`, the increment of `F'` enters the marking's side. -/
theorem IntrinsicSolvedCurveData.realisation_unique_sheet {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) (ch : LegChoice) (cls : PeriodClass) (R₁ R₂ : Realisation)
    (h₁ : c.IsRealisation x ch cls R₁) (h₂ : c.IsRealisation x ch cls R₂)
    (hhead : ∀ p, R₁.pieces.head? = some p → ∀ y₀, Tendsto p.2.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) →
      c.form.SheetAtStart x p.1 y₀ (fun s => HasFinitePartAt s.value (c.startFprime x) ∧
        ((c.form.poly.pder .y).eval x (p.1.point 0) y₀ = 0 →
          s.StartSide (c.startFprime x) (c.entrySign x) c.marking.side.sign)))
    (hsheet : ∀ p ∈ R₁.pieces.tail, ∀ y₀, Tendsto p.2.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) →
      c.form.SheetAtStart x p.1 y₀)
    (hsel : c.StartRootUnique x) :
    List.Forall₂ PieceAgree R₁.pieces R₂.pieces ∧ R₁.prefixLen = R₂.prefixLen := by
  obtain ⟨hm1, hp1, ha1, hl1, hh1⟩ := h₁
  obtain ⟨hm2, hp2, ha2, hl2, hh2⟩ := h₂
  refine ⟨?_, hp1.trans hp2.symm⟩
  refine chain_agree c.form x (fun l y₀ s => HasFinitePartAt s.value (c.startFprime x) ∧
      ((c.form.poly.pder .y).eval x (l.point 0) y₀ = 0 →
        s.StartSide (c.startFprime x) (c.entrySign x) c.marking.side.sign)) R₁.pieces R₂.pieces (hm1.trans hm2.symm) ha1 ha2 hhead hsheet hl1 hl2 ?_
  intro p q hp hq
  obtain ⟨y₁, z₁, hz₁, ⟨sel₁, hs₁, hr₁⟩, t, t'⟩ := hh1 p hp
  obtain ⟨y₂, z₂, hz₂, ⟨sel₂, hs₂, hr₂⟩, u, u'⟩ := hh2 q hq
  have hz : z₁ = z₂ := Option.some.inj (hz₁.symm.trans hz₂)
  have hs : sel₁ = sel₂ := Option.some.inj (hs₁.symm.trans hs₂)
  subst hz hs
  have hy : y₁ = y₂ := hsel z₁ y₁ y₂ sel₁ hz₁ hs₁ hr₁ hr₂
  subst hy
  have hpq : p.1 = q.1 := by
    have h := congrArg List.head? (hm1.trans hm2.symm)
    rw [List.head?_map, List.head?_map, hp, hq] at h
    simpa using h
  exact ⟨y₁, c.startFprime x, c.startF x, t, u, ⟨t.2.1, t'⟩,
    ⟨u.2.1, fun h => by rw [hpq] at h; exact u' h⟩⟩

/-- Uniqueness of the realisation at simple starts (`P_y ≠ 0` at every start and corner limit): the
consequence of `realisation_unique_sheet` used by the chartless routes. -/
theorem IntrinsicSolvedCurveData.realisation_unique {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) (ch : LegChoice) (cls : PeriodClass) (R₁ R₂ : Realisation)
    (h₁ : c.IsRealisation x ch cls R₁) (h₂ : c.IsRealisation x ch cls R₂)
    (hsimple : ∀ p ∈ R₁.pieces, ∀ y₀, Tendsto p.2.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) →
      (c.form.poly.pder .y).eval x (p.1.point 0) y₀ ≠ 0)
    (hsel : c.StartRootUnique x) :
    List.Forall₂ PieceAgree R₁.pieces R₂.pieces ∧ R₁.prefixLen = R₂.prefixLen :=
  c.realisation_unique_sheet x ch cls R₁ R₂ h₁ h₂
    (fun p hp y₀ hy => c.form.sheetAtStart_of_simple x p.1 (hsimple p (List.mem_of_mem_head? hp) y₀ hy) _)
    (fun p hp y₀ hy => c.form.sheetAtStart_of_simple x p.1 (hsimple p (List.mem_of_mem_tail hp) y₀ hy)) hsel

/-! ## Values -/

/-- The integrand of a differential along a leg (P5): `F dz`, `dF`, `z^k dF`, `dF / F`. -/
noncomputable def CurveForm.density {n : ℕ} (f : CurveForm n) (_x : Fin n → ℝ)
    (d : ClosedFormDifferential) (l : Leg) (s : SheetLift) (t : ℝ) : ℂ :=
  let dF : ℂ := s.value t * l.velocity
  match d with
  | .phase => s.phase t * l.velocity
  | .phaseDerivative => dF
  | .phaseDerivativeMoment k => (l.point t) ^ k * dF
  | .logarithmicPhaseDerivative => dF / s.phase t

/-- The end cut of a leg at the cut-off `ε`: `[0, 1 - ε]` (a ray: `[0, 1/ε]`). -/
noncomputable def Leg.endCut (l : Leg) (ε : ℝ) : Set ℝ :=
  match l.shape with
  | .ray => Set.Icc (0 : ℝ) ε⁻¹
  | _ => Set.Icc (0 : ℝ) (1 - ε)

/-- The start cut at the cut-off `ε`: `[ε, ∞)` for the first scored leg, nothing for the others. -/
def startCut (first : Bool) (ε : ℝ) : Set ℝ := if first then Set.Ici ε else Set.univ

/-- The scored legs, the start of the first and the end of the last cut at the cut-off `ε` and taken as
finite parts (Q-H); every other leg is integrated in full. The start of the first leg is truncated exactly as
the end of the last: a one-leg route is cut at both ends in the same variable `ε` (`startCut ∩ endCut`);
a first leg that is not last contributes the finite part of its start-cut integral. A singular start (a
branch point, a log place) is therefore a finite part, as a singular end is. -/
noncomputable def integralFrom {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) :
    Bool → List (Leg × SheetLift) → ℂ
  | _, [] => 0
  | first, [p] => finitePart fun ε : ℝ => ∫ t in startCut first ε ∩ p.1.endCut ε, f.density x d p.1 p.2 t
  | first, p :: q :: r =>
    (if first then finitePart (fun ε : ℝ => ∫ t in Set.Ici ε ∩ p.1.domain, f.density x d p.1 p.2 t)
      else ∫ t in p.1.domain, f.density x d p.1 p.2 t) + integralFrom f x d false (q :: r)

/-- The integral with only the END of the last leg cut (the old semantics, valid at a regular start). -/
noncomputable def integralPlain {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) :
    List (Leg × SheetLift) → ℂ
  | [] => 0
  | [p] => finitePart fun ε : ℝ => ∫ t in p.1.endCut ε, f.density x d p.1 p.2 t
  | p :: q :: r => (∫ t in p.1.domain, f.density x d p.1 p.2 t) + integralPlain f x d (q :: r)

/-- Integral along the SCORED pieces: the Hadamard finite part (Q-H) in the cut-off `ε → 0⁺` at BOTH ends
(`integralFrom`). It equals the plain-end integral when the start is regular (`integral_eq_plain`) and the
sum of the plain integrals when the integrands are continuous on the closed legs
(`integral_eq_sum_of_continuous`). -/
noncomputable def Realisation.integral {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ)
    (R : Realisation) (d : ClosedFormDifferential) : ℂ :=
  integralFrom f x d true R.scored

theorem Realisation.integral_eq_from {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ)
    (R : Realisation) (d : ClosedFormDifferential) :
    R.integral f x d = integralFrom f x d true R.scored := rfl

theorem Realisation.integral_of_scored_nil {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ)
    (R : Realisation) (d : ClosedFormDifferential) (h : R.scored = []) : R.integral f x d = 0 := by
  rw [Realisation.integral_eq_from, h]; rfl

/-- The finite part depends only on the values near `0⁺`. -/
theorem finitePart_congr_ev {I J : ℝ → ℂ} (h : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), I ε = J ε) :
    finitePart I = finitePart J := by
  have key : ∀ e P r L, HasFinitePartE e I P r L ↔ HasFinitePartE e J P r L := by
    intro e P r L
    unfold HasFinitePartE
    refine and_congr_right fun _ => Filter.tendsto_congr' ?_
    filter_upwards [h] with ε hε
    rw [hε]
  unfold finitePart
  simp only [key]

/-- Adding a function that tends to `0` does not change the finite part (existing or not). -/
theorem finitePart_add_tendsto_zero {I J : ℝ → ℂ}
    (hJ : Tendsto J (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    finitePart (fun ε => I ε + J ε) = finitePart I := by
  have key : ∀ e P r L, HasFinitePartE e (fun ε => I ε + J ε) P r L ↔ HasFinitePartE e I P r L := by
    intro e P r L
    unfold HasFinitePartE
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have := h.sub hJ
      rw [sub_zero] at this
      exact this.congr (fun ε => by ring)
    · have := h.add hJ
      rw [add_zero] at this
      exact this.congr (fun ε => by ring)
  unfold finitePart
  simp only [key]

theorem Leg.endCut_subset_domain (l : Leg) {ε : ℝ} (hε : 0 ≤ ε) : l.endCut ε ⊆ l.domain := by
  unfold Leg.endCut Leg.domain
  rcases hs : l.shape with _ | _ | _
  · simp only [hs]; exact Set.Icc_subset_Icc_right (by linarith)
  · simp only [hs]; exact fun t ht => ht.1
  · simp only [hs]; exact Set.Icc_subset_Icc_right (by linarith)

theorem Leg.measurableSet_endCut (l : Leg) (ε : ℝ) : MeasurableSet (l.endCut ε) := by
  unfold Leg.endCut; split <;> exact measurableSet_Icc

theorem Leg.measurableSet_domain (l : Leg) : MeasurableSet l.domain := by
  unfold Leg.domain; split <;> first | exact measurableSet_Icc | exact measurableSet_Ici

theorem measurableSet_startCut (first : Bool) (ε : ℝ) : MeasurableSet (startCut first ε) := by
  unfold startCut; split <;> first | exact measurableSet_Ici | exact MeasurableSet.univ

/-- The start of the first scored leg is regular: the integrand is integrable near `0`, integrable on the end
cuts `[0, 1-ε]` (a ray: `[0, 1/ε]`) for small `ε`, and on the whole domain when the leg is not the last. -/
def Realisation.StartRegular {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    (R : Realisation) : Prop :=
  ∀ p, R.scored.head? = some p →
    (∃ b₀ : ℝ, 0 < b₀ ∧ IntegrableOn (fun t => f.density x d p.1 p.2 t) (Set.Icc 0 b₀)) ∧
    (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), IntegrableOn (fun t => f.density x d p.1 p.2 t) (p.1.endCut ε)) ∧
    (2 ≤ R.scored.length → IntegrableOn (fun t => f.density x d p.1 p.2 t) p.1.domain)

/-! ### Cut integrals of integrable and continuous integrands -/

theorem Leg.domain_eq_Icc {l : Leg} (h : l.shape ≠ LegShape.ray) : l.domain = Set.Icc 0 1 := by
  unfold Leg.domain
  split <;> first | rfl | (exfalso; apply h; assumption)

theorem Leg.endCut_eq_Icc {l : Leg} (h : l.shape ≠ LegShape.ray) (ε : ℝ) :
    l.endCut ε = Set.Icc 0 (1 - ε) := by
  unfold Leg.endCut
  split <;> first | rfl | (exfalso; apply h; assumption)

theorem startCut_inter_Icc (first : Bool) {ε : ℝ} (hε : 0 ≤ ε) (b : ℝ) :
    startCut first ε ∩ Set.Icc 0 b = Set.Icc (if first then ε else 0) b := by
  cases first
  · simp [startCut]
  · ext t
    simp only [startCut, if_true, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hε.trans h1, h3⟩

/-- On `[0,1]`: the integral over `[lo, hi]` is the difference of the primitives. -/
theorem integral_Icc_eq_sub {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ∫ t in Set.Icc a b, g t = (∫ t in (0 : ℝ)..b, g t) - ∫ t in (0 : ℝ)..a, g t := by
  have hII : ∀ u ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable g MeasureTheory.volume 0 u := fun u hu =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).2 (hg.mono_set (Set.Icc_subset_Icc_right hu.2))
  rw [intervalIntegral.integral_interval_sub_left (hII b hb) (hII a ha), intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]

theorem tendsto_integral_Icc_of_ends {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1))
    {lo hi : ℝ → ℝ}
    (hlo : Tendsto lo (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Icc 0 1)))
    (hhi : Tendsto hi (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Icc 0 1)))
    (hord : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), lo ε ≤ hi ε) :
    Tendsto (fun ε => ∫ t in Set.Icc (lo ε) (hi ε), g t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in (0 : ℝ)..1, g t)) := by
  have hint : IntegrableOn g (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact hg
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le zero_le_one] at hc
  have h1 := (hc 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hhi
  have h0 := (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hlo
  have h := h1.sub h0
  simp only [intervalIntegral.integral_same, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hord, (tendsto_nhdsWithin_iff.1 hlo).2, (tendsto_nhdsWithin_iff.1 hhi).2] with ε h1 h2 h3
  exact (integral_Icc_eq_sub hg h2 h3 h1).symm

theorem tendsto_lo_Icc (first : Bool) :
    Tendsto (fun ε : ℝ => if first then ε else 0) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Icc 0 1)) := by
  cases first
  · exact tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Filter.Eventually.of_forall fun _ =>
      ⟨le_rfl, zero_le_one⟩⟩
  · refine tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact ⟨hε.1.le, hε.2.le⟩

theorem tendsto_hi_Icc (up : Bool) :
    Tendsto (fun ε : ℝ => if up then 1 - ε else 1) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Icc 0 1)) := by
  cases up
  · exact tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Filter.Eventually.of_forall fun _ =>
      ⟨zero_le_one, le_rfl⟩⟩
  · show Tendsto (fun ε : ℝ => 1 - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Icc 0 1))
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => 1 - ε) (nhds 0) (nhds (1 - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact ⟨by linarith [hε.2], by linarith [hε.1]⟩

theorem tendsto_cut_Icc {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1)) (first up : Bool) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Icc (if first then ε else 0) (if up then 1 - ε else 1), g t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in (0 : ℝ)..1, g t)) := by
  refine tendsto_integral_Icc_of_ends hg (tendsto_lo_Icc first) (tendsto_hi_Icc up) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  cases first <;> cases up <;> simp <;> linarith [hε.1, hε.2]

theorem integralFrom_false_eq_plain {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) :
    ∀ L : List (Leg × SheetLift), integralFrom f x d false L = integralPlain f x d L
  | [] => rfl
  | [p] => by
    simp only [integralFrom, integralPlain]
    congr 1
    funext ε
    simp [startCut]
  | p :: q :: r => by
    simp only [integralFrom, integralPlain, Bool.false_eq_true, ↓reduceIte]
    rw [integralFrom_false_eq_plain f x d (q :: r)]

theorem integral_Icc_start_cut {g : ℝ → ℂ} {b ε : ℝ} (hg : IntegrableOn g (Set.Icc 0 b)) (h0 : 0 ≤ ε)
    (hε : ε ≤ b) :
    ∫ t in Set.Icc 0 b, g t = (∫ t in (0 : ℝ)..ε, g t) + ∫ t in Set.Icc ε b, g t := by
  have h1 : IntervalIntegrable g MeasureTheory.volume 0 ε :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).2 (hg.mono_set (Set.Icc_subset_Icc_right hε))
  have h2 : IntervalIntegrable g MeasureTheory.volume ε b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hε).2 (hg.mono_set (Set.Icc_subset_Icc_left h0))
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (h0.trans hε), ← intervalIntegral.integral_of_le hε,
    intervalIntegral.integral_add_adjacent_intervals h1 h2]

theorem tendsto_integral_zero_eps {g : ℝ → ℂ} {b : ℝ} (hb : 0 < b) (hg : IntegrableOn g (Set.Icc 0 b)) :
    Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..ε, g t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hint : IntegrableOn g (Set.uIcc (0 : ℝ) b) := by
    rw [Set.uIcc_of_le hb.le]; exact hg
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le hb.le] at hc
  have h0 := (hc 0 ⟨le_rfl, hb.le⟩).tendsto
  simp only [intervalIntegral.integral_same] at h0
  have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Icc 0 b)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
    exact ⟨hε.1.le, hε.2.le⟩
  exact h0.comp hid

theorem Leg.endCut_subset_Ici (l : Leg) (ε : ℝ) : l.endCut ε ⊆ Set.Ici 0 := by
  unfold Leg.endCut
  split <;> exact fun t ht => ht.1

theorem Leg.Icc_subset_endCut (l : Leg) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    Set.Icc 0 ε ⊆ l.endCut ε := by
  unfold Leg.endCut
  split
  · refine Set.Icc_subset_Icc_right ?_
    exact h1.trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans (one_le_inv_iff₀.2 ⟨h0, h1.trans (by norm_num)⟩))
  · exact Set.Icc_subset_Icc_right (by linarith)

theorem Leg.Icc_subset_domain (l : Leg) : Set.Icc (0 : ℝ) 1 ⊆ l.domain := by
  unfold Leg.domain
  split <;> first | exact subset_rfl | exact fun t ht => ht.1

/-- Cutting the start of a set `S ⊆ [0, ∞)` that contains `[0, ε]`. -/
theorem integral_Ici_inter_eq {g : ℝ → ℂ} {S : Set ℝ} {ε : ℝ} (hS0 : S ⊆ Set.Ici 0)
    (hεS : Set.Icc 0 ε ⊆ S) (hg : IntegrableOn g S) (hε : 0 ≤ ε) :
    ∫ t in Set.Ici ε ∩ S, g t = (∫ t in S, g t) - ∫ t in (0 : ℝ)..ε, g t := by
  have h := MeasureTheory.integral_inter_add_diff (measurableSet_Ici (a := ε)) hg
  have hdiff : S \ Set.Ici ε = Set.Ico 0 ε := by
    ext t
    simp only [Set.mem_diff, Set.mem_Ici, Set.mem_Ico, not_le]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hS0 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨hεS ⟨h1, h2.le⟩, h2⟩
  rw [hdiff, Set.inter_comm] at h
  have e : ∫ t in Set.Ico 0 ε, g t = ∫ t in (0 : ℝ)..ε, g t := by
    rw [intervalIntegral.integral_of_le hε, integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  linear_combination h - e

theorem finitePart_Ici_inter_domain {l : Leg} {g : ℝ → ℂ} (hi : IntegrableOn g l.domain) :
    finitePart (fun ε : ℝ => ∫ t in Set.Ici ε ∩ l.domain, g t) = ∫ t in l.domain, g t := by
  have hJ : Tendsto (fun ε : ℝ => (∫ t in l.domain, g t) - ∫ t in (0 : ℝ)..ε, g t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in l.domain, g t)) := by
    simpa using (tendsto_const_nhds (x := ∫ t in l.domain, g t)).sub
      (tendsto_integral_zero_eps (b := 1) one_pos (hi.mono_set l.Icc_subset_domain))
  refine (HasFinitePartAt.of_tendsto (hJ.congr' ?_)).finitePart_eq
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  have hS0 : l.domain ⊆ Set.Ici 0 := by
    unfold Leg.domain; split <;> first | exact subset_rfl | exact fun t ht => ht.1
  exact (integral_Ici_inter_eq hS0 (Set.Icc_subset_Icc_right hε.2.le |>.trans l.Icc_subset_domain) hi
    hε.1.le).symm

/-- At a regular start the new semantics is the old one (only the end of the last leg cut). -/
theorem integralFrom_true_eq_plain {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) :
    ∀ L : List (Leg × SheetLift),
      (∀ p, L.head? = some p →
        (∃ b₀ : ℝ, 0 < b₀ ∧ IntegrableOn (fun t => f.density x d p.1 p.2 t) (Set.Icc 0 b₀)) ∧
        (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          IntegrableOn (fun t => f.density x d p.1 p.2 t) (p.1.endCut ε)) ∧
        (2 ≤ L.length → IntegrableOn (fun t => f.density x d p.1 p.2 t) p.1.domain)) →
      integralFrom f x d true L = integralPlain f x d L
  | [], _ => rfl
  | [p], h => by
    obtain ⟨⟨b₀, hb₀, hI0⟩, hev, -⟩ := h p rfl
    simp only [integralFrom, integralPlain]
    have hJ : Tendsto (fun ε : ℝ => -(∫ t in (0 : ℝ)..ε, f.density x d p.1 p.2 t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (tendsto_integral_zero_eps hb₀ hI0).neg
    have e1 : (fun ε : ℝ => ∫ t in startCut true ε ∩ p.1.endCut ε, f.density x d p.1 p.2 t) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ => (∫ t in p.1.endCut ε, f.density x d p.1 p.2 t) +
          -(∫ t in (0 : ℝ)..ε, f.density x d p.1 p.2 t)) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), hev] with ε hε hi
      have := integral_Ici_inter_eq (p.1.endCut_subset_Ici ε) (p.1.Icc_subset_endCut hε.1 hε.2.le) hi hε.1.le
      show ∫ t in Set.Ici ε ∩ p.1.endCut ε, _ = _
      rw [this]
      ring
    rw [finitePart_congr_ev e1, finitePart_add_tendsto_zero hJ]
  | p :: q :: r, h => by
    obtain ⟨-, -, hfull⟩ := h p rfl
    have hfull := hfull (by simp)
    simp only [integralFrom, integralPlain, ↓reduceIte]
    rw [finitePart_Ici_inter_domain hfull, integralFrom_false_eq_plain f x d (q :: r)]

theorem startRegular_of_integrable {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    (R : Realisation)
    (hint : ∀ p ∈ R.scored, IntegrableOn (fun t => f.density x d p.1 p.2 t) p.1.domain) :
    R.StartRegular f x d := by
  intro p hp
  have hm : p ∈ R.scored := List.mem_of_mem_head? hp
  have hi := hint p hm
  refine ⟨⟨1, one_pos, hi.mono_set p.1.Icc_subset_domain⟩, ?_, fun _ => hi⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hi.mono_set (p.1.endCut_subset_domain (le_of_lt hε))

theorem Realisation.integral_eq_plain {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    (R : Realisation) (hreg : R.StartRegular f x d) :
    R.integral f x d = integralPlain f x d R.scored :=
  integralFrom_true_eq_plain f x d R.scored hreg

/-- The plain-end integral as the sum of the full integrals of all but the last leg and the finite part of the
last leg's end-cut integral. -/
theorem integralPlain_eq_split {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) :
    ∀ (L : List (Leg × SheetLift)) (last : Leg × SheetLift), L.getLast? = some last →
      integralPlain f x d L = ((L.dropLast).map fun p => ∫ t in p.1.domain, f.density x d p.1 p.2 t).sum +
        finitePart fun ε : ℝ => ∫ t in
          (match last.1.shape with | .ray => Set.Icc (0 : ℝ) ε⁻¹ | _ => Set.Icc (0 : ℝ) (1 - ε)),
          f.density x d last.1 last.2 t
  | [], last, h => by simp at h
  | [p], last, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    have e : ([p] : List (Leg × SheetLift)).dropLast = [] := rfl
    rw [e]
    simp only [integralPlain, List.map_nil, List.sum_nil, zero_add]
    rfl
  | p :: q :: r, last, h => by
    have h1 : (p :: q :: r).getLast? = (q :: r).getLast? := List.getLast?_cons_cons ..
    rw [h1] at h
    have h2 : (p :: q :: r).dropLast = p :: (q :: r).dropLast := by
      simp [List.dropLast_cons_of_ne_nil]
    simp only [integralPlain, h2, List.map_cons, List.sum_cons]
    rw [integralPlain_eq_split f x d (q :: r) last h, add_assoc]

/-- Integrable integrands on closed chord legs: the integral is the sum of the plain integrals. -/
theorem integralFrom_eq_sum {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) :
    ∀ (L : List (Leg × SheetLift)) (first : Bool),
      (∀ p ∈ L, p.1.shape ≠ LegShape.ray ∧
        IntegrableOn (fun t => f.density x d p.1 p.2 t) (Set.Icc (0 : ℝ) 1)) →
      integralFrom f x d first L = (L.map fun p => ∫ t in p.1.domain, f.density x d p.1 p.2 t).sum
  | [], _, _ => by simp [integralFrom]
  | [p], first, h => by
    obtain ⟨hs, hi⟩ := h p (by simp)
    simp only [integralFrom, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Leg.domain_eq_Icc hs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    refine (HasFinitePartAt.of_tendsto ((tendsto_cut_Icc hi first true).congr' ?_)).finitePart_eq
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Leg.endCut_eq_Icc hs, startCut_inter_Icc first hε.le]
    try simp
  | p :: q :: r, first, h => by
    obtain ⟨hs, hi⟩ := h p (by simp)
    simp only [integralFrom, List.map_cons, List.sum_cons]
    rw [integralFrom_eq_sum f x d (q :: r) false (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))]
    congr 1
    cases first
    · rfl
    · simpa using finitePart_Ici_inter_domain (by rw [Leg.domain_eq_Icc hs]; exact hi)

/-- Continuous integrands on closed chord legs: the realisation integral is the sum of the plain integrals. -/
theorem Realisation.integral_eq_sum_of_continuous {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ)
    (R : Realisation) (d : ClosedFormDifferential)
    (hc : ∀ p ∈ R.scored, p.1.shape ≠ LegShape.ray ∧
      ContinuousOn (fun t => f.density x d p.1 p.2 t) (Set.Icc (0 : ℝ) 1)) :
    R.integral f x d = (R.scored.map fun p => ∫ t in p.1.domain, f.density x d p.1 p.2 t).sum :=
  integralFrom_eq_sum f x d R.scored true (fun p hp => ⟨(hc p hp).1, (hc p hp).2.integrableOn_Icc⟩)

/-! ### Congruence under `PieceAgree` -/

theorem PieceAgree.setIntegral_eq {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    {p q : Leg × SheetLift} (h : PieceAgree p q) {A : Set ℝ} (hA : MeasurableSet A)
    (hAd : A ⊆ p.1.domain) :
    ∫ t in A, f.density x d p.1 p.2 t = ∫ t in A, f.density x d q.1 q.2 t := by
  obtain ⟨hl, hint⟩ := h
  rw [← hl]
  have hne0 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simp
  have hne1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 := by
    rw [MeasureTheory.ae_iff]; simp
  refine MeasureTheory.setIntegral_congr_ae hA ?_
  filter_upwards [hne0, hne1] with t h0 h1 htA
  have htd := hAd htA
  have hI : t ∈ p.1.interior := by
    unfold Leg.domain at htd
    unfold Leg.interior
    rcases hs : p.1.shape with _ | _ | _
    · simp only [hs] at htd
      exact ⟨lt_of_le_of_ne htd.1 (Ne.symm h0), lt_of_le_of_ne htd.2 h1⟩
    · simp only [hs] at htd
      exact lt_of_le_of_ne htd (Ne.symm h0)
    · simp only [hs] at htd
      exact ⟨lt_of_le_of_ne htd.1 (Ne.symm h0), lt_of_le_of_ne htd.2 h1⟩
  obtain ⟨-, hv, hp⟩ := hint t hI
  simp only [CurveForm.density, hv, hp]

theorem integralFrom_congr {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) :
    ∀ {L₁ L₂ : List (Leg × SheetLift)} (first : Bool), List.Forall₂ PieceAgree L₁ L₂ →
      integralFrom f x d first L₁ = integralFrom f x d first L₂
  | _, _, _, List.Forall₂.nil => rfl
  | _, _, first, List.Forall₂.cons (a := p) (b := p') hpp hrest => by
    cases hrest with
    | nil =>
      simp only [integralFrom]
      refine finitePart_congr_pos (fun ε hε => ?_)
      exact (hpp.setIntegral_eq f x d ((measurableSet_startCut first ε).inter (p.1.measurableSet_endCut ε))
        (fun t ht => p.1.endCut_subset_domain hε.le ht.2)).trans (by rw [hpp.1])
    | cons hqq hrest' =>
      simp only [integralFrom]
      have h1 : (if first then finitePart (fun ε : ℝ => ∫ t in Set.Ici ε ∩ p.1.domain,
            f.density x d p.1 p.2 t) else ∫ t in p.1.domain, f.density x d p.1 p.2 t) =
          (if first then finitePart (fun ε : ℝ => ∫ t in Set.Ici ε ∩ p'.1.domain,
            f.density x d p'.1 p'.2 t) else ∫ t in p'.1.domain, f.density x d p'.1 p'.2 t) := by
        cases first
        · simpa using (hpp.setIntegral_eq f x d p.1.measurableSet_domain (subset_refl _)).trans
            (by rw [hpp.1])
        · simp only [↓reduceIte]
          refine finitePart_congr_pos (fun ε hε => ?_)
          exact (hpp.setIntegral_eq f x d (measurableSet_Ici.inter p.1.measurableSet_domain)
            (fun t ht => ht.2)).trans (by rw [hpp.1])
      rw [h1, integralFrom_congr f x d false (List.Forall₂.cons hqq hrest')]

theorem Realisation.integral_congr_agree {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    {R1 R2 : Realisation} (hp : R1.prefixLen = R2.prefixLen)
    (h : List.Forall₂ PieceAgree R1.pieces R2.pieces) : R1.integral f x d = R2.integral f x d := by
  unfold Realisation.integral
  refine integralFrom_congr f x d true ?_
  unfold Realisation.scored
  rw [hp]
  have : ∀ (k : ℕ) {L1 L2 : List (Leg × SheetLift)}, List.Forall₂ PieceAgree L1 L2 →
      List.Forall₂ PieceAgree (L1.drop k) (L2.drop k) := by
    intro k
    induction k with
    | zero => intro _ _ h; simpa using h
    | succ k ih =>
      intro L1 L2 h
      cases h with
      | nil => simp
      | cons h1 h2 => simpa using ih h2
  exact this _ h

/-! ### Singular starts and ends: the pieces of a cut integral

For the chart lemmas of the wiring. A chord leg `[0,1]` cut at both ends splits at interior points `t₀ ≤ t₁`:
the start part `∫_ε^{t₀}` (`finitePart_chord_start`), a constant, and the end part `∫_{t₁}^{1-ε}`
(`finitePart_chord_end`); a regular start (integrable near `0`) is invisible. -/

theorem integral_Icc_chart_both {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Ioo 0 1)) {t₀ t₁ ε : ℝ}
    (h0 : 0 < ε) (hε0 : ε ≤ t₀) (h01 : t₀ ≤ t₁) (hε1 : t₁ ≤ 1 - ε) (h1 : ε < 1) :
    ∫ t in Set.Icc ε (1 - ε), g t =
      (∫ t in ε..t₀, g t) + (∫ t in t₀..t₁, g t) + ∫ t in t₁..(1 - ε), g t := by
  have hsub : ∀ {a b : ℝ}, ε ≤ a → a ≤ b → b ≤ 1 - ε →
      IntervalIntegrable g MeasureTheory.volume a b := fun {a b} ha hab hb => by
    refine ContinuousOn.intervalIntegrable (hg.mono ?_)
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hε0 (by linarith))
    (hsub hε0 h01 hε1)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl (hε0.trans h01) hε1)
    (hsub (hε0.trans h01) hε1 le_rfl)
  linear_combination (-1 : ℂ) * e2 - e1

/-- A chord leg cut at both ends, singular at both: the start finite part, the middle integral, the end finite
part (the start part is `finitePart_chord_start` with `c = t₀`, the end part `finitePart_chord_end` with
`c = 1 - t₁`). -/
theorem hasFinitePartAt_Icc_chart_both {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Ioo 0 1)) {t₀ t₁ : ℝ}
    (h0 : 0 < t₀) (h01 : t₀ ≤ t₁) (h1 : t₁ < 1) {A B : ℂ}
    (hA : HasFinitePartAt (fun ε => ∫ t in ε..t₀, g t) A)
    (hB : HasFinitePartAt (fun ε => ∫ t in t₁..(1 - ε), g t) B) :
    HasFinitePartAt (fun ε => ∫ t in Set.Icc ε (1 - ε), g t) (A + (∫ t in t₀..t₁, g t) + B) := by
  have h := (hA.add_tendsto (tendsto_const_nhds (x := ∫ t in t₀..t₁, g t))).add hB
  refine HasFinitePartAt.congr ?_ h
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min t₀ (1 - t₁) by
    exact lt_min h0 (by linarith))] with ε hε
  have a1 := lt_min_iff.1 hε.2
  have := integral_Icc_chart_both hg hε.1 a1.1.le h01 (by linarith [a1.2]) (by linarith [hε.1, a1.2, h0, h01])
  rw [this]

/-- Start singular, end regular (`g` continuous on `(0,1]`): `∫_ε^1`. -/
theorem hasFinitePartAt_Icc_chart_start {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Ioc 0 1)) {t₀ : ℝ}
    (h0 : 0 < t₀) (h1 : t₀ ≤ 1) {A : ℂ}
    (hA : HasFinitePartAt (fun ε => ∫ t in ε..t₀, g t) A) :
    HasFinitePartAt (fun ε => ∫ t in Set.Icc ε 1, g t) (A + ∫ t in t₀..1, g t) := by
  refine HasFinitePartAt.congr ?_ (hA.add_tendsto (tendsto_const_nhds (x := ∫ t in t₀..1, g t)))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t₀ from h0)] with ε hε
  have hsub : ∀ {a b : ℝ}, ε ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable g MeasureTheory.volume a b := fun {a b} ha hab hb => by
    refine ContinuousOn.intervalIntegrable (hg.mono ?_)
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact ⟨by linarith [ht.1, hε.1], ht.2.trans hb⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hε.2])]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hε.2.le h1)
    (hsub hε.2.le h1 le_rfl)
  linear_combination e1

/-- A regular start (integrable near `0`) is invisible: cutting `[0, 1-ε]` at `ε` as well does not change a
finite part. -/
theorem hasFinitePartAt_cut_regular_start {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1)) {L : ℂ}
    (hE : HasFinitePartAt (fun ε => ∫ t in Set.Icc 0 (1 - ε), g t) L) :
    HasFinitePartAt (fun ε => ∫ t in Set.Icc ε (1 - ε), g t) L := by
  have hint : IntegrableOn g (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact hg
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le zero_le_one] at hc
  have h0 := (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp (tendsto_lo_Icc true)
  simp only [intervalIntegral.integral_same] at h0
  have hJ : Tendsto (fun ε : ℝ => -(∫ t in (0 : ℝ)..ε, g t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using h0.neg
  have h := hE.add_tendsto hJ
  rw [add_zero] at h
  refine HasFinitePartAt.congr ?_ h
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have e1 := integral_Icc_eq_sub hg (a := ε) (b := 1 - ε) ⟨hε.1.le, by linarith [hε.2]⟩
    ⟨by linarith [hε.2], by linarith [hε.1]⟩ (by linarith [hε.2])
  have e2 := integral_Icc_eq_sub hg (a := 0) (b := 1 - ε) ⟨le_rfl, zero_le_one⟩
    ⟨by linarith [hε.2], by linarith [hε.1]⟩ (by linarith [hε.2])
  rw [e1, e2]
  simp only [intervalIntegral.integral_same]
  ring

def componentPick : ClosedFormComponent → ℂ → ℝ
  | .real, z => z.re
  | .imaginary, z => z.im

noncomputable def PeriodTerm.value {n : ℕ} (c : IntrinsicSolvedCurveData n) (ch : LegChoice)
    (x : Fin n → ℝ) (t : PeriodTerm) : ℝ :=
  (t.coefficient : ℝ) * componentPick t.component
    ((c.realisation x ch t.pathClass).integral c.form x t.differential)

noncomputable def NormalizationRow.value {n : ℕ} (c : IntrinsicSolvedCurveData n) (ch : LegChoice)
    (x : Fin n → ℝ) (r : NormalizationRow n) : ℝ :=
  (r.periodTerms.map fun t => t.value c ch x).sum + sturmScalarValue x r.algebraicTerm +
    (r.logTerms.map fun l => (l.1 : ℝ) * Real.log (sturmScalarValue x l.2)).sum +
    (r.piTerm : ℝ) * Real.pi

noncomputable def normalizationMap {n : ℕ} (c : IntrinsicSolvedCurveData n) (ch : LegChoice) :
    (Fin n → ℝ) → (Fin n → ℝ) :=
  fun x i => (c.form.normalization i).value c ch x

noncomputable def NormalizationRow.partial {n : ℕ} (c : IntrinsicSolvedCurveData n) (ch : LegChoice)
    (b : CertifiedParameters n) (x : Fin n → ℝ) (r : NormalizationRow n) (j : Fin n) : ℝ :=
  fderivWithin ℝ (fun y => r.value c ch y) {y | b.Mem y} x (Pi.single j 1)

noncomputable def rowPartial {n : ℕ} (c : IntrinsicSolvedCurveData n) (ch : LegChoice)
    (b : CertifiedParameters n) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (c.form.normalization i).partial c ch b x j

noncomputable def normalizationJacobian {n : ℕ} (c : IntrinsicSolvedCurveData n) (ch : LegChoice)
    (b : CertifiedParameters n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => rowPartial c ch b x i j

/-! ## The periodless part of the differentiability proofs (kept) -/

theorem differentiable_finset_prod' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (h : ∀ i, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x => ∏ i ∈ s, f i x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

/-- A scalar closed form is smooth in the parameters. -/
theorem sturmScalarValue_differentiable {n : ℕ} (p : SturmScalarExpr n) :
    Differentiable ℝ (fun x : Fin n → ℝ => sturmScalarValue x p) := by
  induction p with
  | nil => simp [sturmScalarValue, CandidatePolynomial.eval]
  | cons t rest ih =>
    have e : (fun x : Fin n → ℝ => sturmScalarValue x (t :: rest)) =
        fun x => (t.coeff : ℝ) * ∏ i, x i ^ t.powers i + sturmScalarValue x rest := by
      funext x
      simp [sturmScalarValue, CandidatePolynomial.eval, CandidatePolynomial.evalMonomial]
    rw [e]
    refine Differentiable.add (Differentiable.const_mul ?_ _) ih
    exact differentiable_finset_prod' Finset.univ (fun i (x : Fin n → ℝ) => x i ^ t.powers i)
      fun i => (differentiable_apply (𝕜 := ℝ) i).pow (t.powers i)

theorem logSum_differentiableAt {n : ℕ} (L : List (ℚ × SturmScalarExpr n)) (x : Fin n → ℝ)
    (h : ∀ l ∈ L, 0 < sturmScalarValue x l.2) :
    DifferentiableAt ℝ
      (fun y : Fin n → ℝ => (L.map fun l => (l.1 : ℝ) * Real.log (sturmScalarValue y l.2)).sum) x := by
  induction L with
  | nil => simp
  | cons l rest ih =>
    simp only [List.map_cons, List.sum_cons]
    refine DifferentiableAt.add (DifferentiableAt.const_mul ?_ _)
      (ih fun m hm => h m (List.mem_cons_of_mem _ hm))
    exact ((sturmScalarValue_differentiable l.2) x).log
      (h l (List.mem_cons_self ..)).ne'

theorem NormalizationRow.value_of_periodless {n : ℕ} (c : IntrinsicSolvedCurveData n) (ch : LegChoice)
    (r : NormalizationRow n) (h : r.periodTerms = []) (x : Fin n → ℝ) :
    r.value c ch x = sturmScalarValue x r.algebraicTerm +
      (r.logTerms.map fun l => (l.1 : ℝ) * Real.log (sturmScalarValue x l.2)).sum +
      (r.piTerm : ℝ) * Real.pi := by
  simp [NormalizationRow.value, h]

theorem NormalizationRow.differentiableAt_value_of_periodless {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (ch : LegChoice) (r : NormalizationRow n) (h : r.periodTerms = []) {x : Fin n → ℝ}
    (hl : ∀ l ∈ r.logTerms, 0 < sturmScalarValue x l.2) :
    DifferentiableAt ℝ (fun y => r.value c ch y) x := by
  have e : (fun y => r.value c ch y) = fun y => sturmScalarValue y r.algebraicTerm +
      (r.logTerms.map fun l => (l.1 : ℝ) * Real.log (sturmScalarValue y l.2)).sum +
      (r.piTerm : ℝ) * Real.pi := funext fun y => r.value_of_periodless c ch h y
  rw [e]
  exact ((sturmScalarValue_differentiable _ x).add (logSum_differentiableAt _ x hl)).add
    (differentiableAt_const _)


end CatalanCore.Uniform.Decay.Machine
