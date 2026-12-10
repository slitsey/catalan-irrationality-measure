module

public import CatalanCore.Uniform.Decay.Machine.Period
public import CatalanCore.Uniform.Decay.Machine.Eval.Route
public import CatalanCore.Uniform.Decay.Machine.Eval.Pi
public import CatalanCore.Uniform.Decay.Machine.Eval.RowAlg
public import CatalanCore.Uniform.Decay.Machine.Eval.RoutePiece

@[expose] public section

/-!# DF05 proof wave, group D (pw-rows): soundness of value and row enclosures

This file is UPSTREAM of `Eval/Assemble` (no import of it). It proves the generic lemmas whose conclusions
are the bodies of `periodTermEnclosure?_sound`, `valueEnclosureOf_sound` and `rowEnclosureOf_sound`;
`Assemble` discharges the three by unfolding its definitions and applying these (recipes in NOTES-pw.md).

* `componentInterval`, `periodTermValue_contains`: a ball containing the realisation integral gives the
  scaled component interval containing `PeriodTerm.value`.
* `valueParts_contains`: the sum of the period, log, algebraic and `π` enclosures contains
  `NormalizationRow.value`.
* `periodlessPartial_contains`, `rowPartial_contains`: the partials of a row without period terms.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormDifferential ClosedFormComponent ClosedFormComplexPolynomial
   ClosedFormScalarExpr)
open CatalanCore.Uniform.Decay.Machine.Eval

/-! ## 1. Period terms: from a ball around the integral to the scaled component -/

/-- The real or imaginary part of a ball, as a rational interval. -/
def componentInterval (S : ℕ) (comp : ClosedFormComponent) (I : FBall) : RatInterval :=
  match comp with
  | .real => fballReInterval S I
  | .imaginary => fballImInterval S I

theorem componentInterval_sound {S : ℕ} (hS : 0 < S) (comp : ClosedFormComponent) {I : FBall} {w : ℂ}
    (h : I.Contains S w) : (componentInterval S comp I).Contains (componentPick comp w) := by
  cases comp
  · exact fballReInterval_sound hS h
  · exact fballImInterval_sound hS h

/-- If a ball contains the integral of the realisation of the term's class, the scaled component interval
contains the term's value. -/
theorem periodTermValue_contains {n : ℕ} {S : ℕ} (hS : 0 < S) (c : IntrinsicSolvedCurveData n)
    (ch : LegChoice) (x : Fin n → ℝ) (t : PeriodTerm) {I : FBall}
    (h : I.Contains S ((c.realisation x ch t.pathClass).integral c.form x t.differential)) :
    (RatInterval.scale t.coefficient (componentInterval S t.component I)).Contains
      (t.value c ch x) := by
  unfold PeriodTerm.value
  exact RatInterval.contains_scale (componentInterval_sound hS _ h) _

/-! ## 2. The value of a row -/

/-- The parts of `valueEnclosureOf`, summed: the enclosures of the period terms (`f`), of the logarithm
terms, of the algebraic term and of the `π` term. -/
theorem valueParts_contains {n : ℕ} (st : Settings) (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (ch : LegChoice) (r : NormalizationRow n) {x : Fin n → ℝ}
    (hx : b.Mem x) (f : PeriodTerm → Option RatInterval)
    (hf : ∀ t ∈ r.periodTerms, ∀ I, f t = some I → I.Contains (t.value c ch x))
    (hper : (r.periodTerms.map f).all Option.isSome = true)
    (hlog : (r.logTerms.map (logTermEnclosure? st b)).all Option.isSome = true)
    (hpos : logTermsPositive b r = true) :
    (((r.periodTerms.map f).filterMap id ++ (r.logTerms.map (logTermEnclosure? st b)).filterMap id ++
        [scalarEnclosure b r.algebraicTerm,
          RatInterval.scale r.piTerm
            (fballReInterval (scaleOf st.bits)
              (piBall (scaleOf st.bits) st.newtonIters st.taylorTerms))]).foldl
        RatInterval.add ⟨0, 0⟩).Contains (r.value c ch x) := by
  have hS := scaleOf_pos st.bits
  have hlpos := logTermsPositive_sound b r hpos hx
  have h0 : (⟨0, 0⟩ : RatInterval).Contains 0 := ⟨by simp, by simp⟩
  have h1 := foldl_add_contains r.periodTerms f (fun t => t.value c ch x) hf hper h0
  have h2 := foldl_add_contains r.logTerms (logTermEnclosure? st b)
    (fun l => (l.1 : ℝ) * Real.log (sturmScalarValue x l.2))
    (fun l hl I hI => logTermEnclosure?_sound st b l hI hx (hlpos l hl)) hlog h1
  have h3 := RatInterval.contains_add h2 (scalarEnclosure_sound b r.algebraicTerm hx)
  have h4 := RatInterval.contains_add h3
    (piTerm_sound hS st.newtonIters st.taylorTerms r.piTerm)
  rw [List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have e : r.value c ch x = 0 + (r.periodTerms.map fun t => t.value c ch x).sum +
      (r.logTerms.map fun l => (l.1 : ℝ) * Real.log (sturmScalarValue x l.2)).sum +
      sturmScalarValue x r.algebraicTerm + (r.piTerm : ℝ) * Real.pi := by
    unfold NormalizationRow.value; ring
  rw [e]
  exact h4

/-! ## 3. Partials of a row without period terms -/

/-- The interval of `∂_j` of a period-free row: the algebraic derivative plus the logarithmic partials. -/
theorem periodlessPartial_contains {n : ℕ} (c : IntrinsicSolvedCurveData n) (ch : LegChoice)
    (b : CertifiedParameters n) (r : NormalizationRow n) (hr : r.periodTerms = [])
    (hb : boxesNondegenerate b = true) (hpos : logTermsPositive b r = true) {x : Fin n → ℝ}
    (hx : b.Mem x) (j : Fin n) :
    (RatInterval.add (scalarEnclosure b (ClosedFormComplexPolynomial.dPoly j r.algebraicTerm))
      (logPartialInterval b
        (r.logTerms.map fun l => (l.1, l.2, ClosedFormComplexPolynomial.dPoly j l.2)))).Contains
      (r.partial c ch b x j) := by
  have hlpos := logTermsPositive_sound b r hpos hx
  rw [partial_periodless c ch b r hr hb hx hlpos j]
  have hp : ∀ l ∈ r.logTerms.map (fun l => (l.1, l.2, ClosedFormComplexPolynomial.dPoly j l.2)),
      (scalarEnclosure b l.2.1).strictPositive = true := by
    intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact List.all_eq_true.mp hpos l' hl'
  have := logPartialInterval_sound b
    (r.logTerms.map fun l => (l.1, l.2, ClosedFormComplexPolynomial.dPoly j l.2)) hp hx
  rw [List.map_map] at this
  exact RatInterval.contains_add (scalarEnclosure_sound b _ hx) this

/-- If the partials of a row are all computed (`isSome`) from a period-free row, then the row has no
period term, or there is no parameter. -/
theorem periodless_or_dim_zero {n : ℕ} {P : Prop} [Decidable P] (a : Fin n → RatInterval)
    (h : ((List.finRange n).all fun j => (if P then some (a j) else none).isSome) = true) :
    P ∨ n = 0 := by
  by_cases hP : P
  · exact Or.inl hP
  · right
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact h0
    · exfalso
      have := List.all_eq_true.1 h ⟨0, hpos⟩ (List.mem_finRange _)
      simp [hP] at this

/-- The partial intervals of `rowEnclosureOf`: for a row with period terms the evaluator abstains unless
there is no parameter (then the claim is vacuous). -/
theorem rowPartial_contains {n : ℕ} (c : IntrinsicSolvedCurveData n) (ch : LegChoice)
    (b : CertifiedParameters n) (r : NormalizationRow n) (hcase : r.periodTerms = [] ∨ n = 0)
    (hb : boxesNondegenerate b = true) (hpos : logTermsPositive b r = true) {x : Fin n → ℝ}
    (hx : b.Mem x) (j : Fin n) :
    (RatInterval.add (scalarEnclosure b (ClosedFormComplexPolynomial.dPoly j r.algebraicTerm))
      (logPartialInterval b
        (r.logTerms.map fun l => (l.1, l.2, ClosedFormComplexPolynomial.dPoly j l.2)))).Contains
      (r.partial c ch b x j) := by
  rcases hcase with hr | h0
  · exact periodlessPartial_contains c ch b r hr hb hpos hx j
  · subst h0; exact j.elim0


/-! ## 4. From leg integrals to the realisation integral -/

section realisation
open MeasureTheory Filter

theorem foldl_fball_add_contains {S : ℕ} {α : Type*} (g : α → ℂ) :
    ∀ {L : List α} {B : List FBall}, List.Forall₂ (fun b a => b.Contains S (g a)) B L →
      ∀ {A : FBall} {v : ℂ}, A.Contains S v →
        (B.foldl FBall.add A).Contains S (v + (L.map g).sum) := by
  intro L B h
  induction h with
  | nil => intro A v hA; simpa using hA
  | cons hh _ ih =>
    intro A v hA
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [← add_assoc]
    exact ih (FBall.add_sound hA hh)

/-- A function with a limit at `0⁺` has that limit as finite part. -/
theorem finitePart_of_tendsto {I : ℝ → ℂ} {L : ℂ}
    (h : Tendsto I (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) : finitePart I = L :=
  finitePart_eq (P := 0) (r := 0) ⟨by simp, by simpa using h⟩

/-- The truncated integral `∫_{[0,1-ε]}` of a function continuous on `[0,1]` has finite part
`∫_0^1`. -/
theorem finitePart_truncated {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    finitePart (fun ε : ℝ => ∫ t in Set.Icc (0 : ℝ) (1 - ε), g t) = ∫ t in (0 : ℝ)..1, g t := by
  apply finitePart_of_tendsto
  have hint : IntegrableOn g (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact hg.integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le zero_le_one] at hc
  have hcw : ContinuousWithinAt (fun x => ∫ t in (0 : ℝ)..x, g t) (Set.Icc 0 1) 1 :=
    hc 1 ⟨zero_le_one, le_rfl⟩
  have hlim : Tendsto (fun ε : ℝ => 1 - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Icc 0 1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => 1 - ε) (nhds 0) (nhds (1 - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
  refine (hcw.tendsto.comp hlim).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  show (∫ t in (0 : ℝ)..(1 - ε), g t) = ∫ t in Set.Icc (0 : ℝ) (1 - ε), g t
  rw [intervalIntegral.integral_of_le (by linarith [hε.2]), integral_Icc_eq_integral_Ioc]

/-- The integral over the domain of a leg that is not a ray is the interval integral over `[0,1]`. -/
theorem integral_domain_eq_interval (l : Leg) (hl : l.shape ≠ LegShape.ray) (g : ℝ → ℂ) :
    ∫ t in l.domain, g t = ∫ t in (0 : ℝ)..1, g t := by
  have : l.domain = Set.Icc 0 1 := by
    unfold Leg.domain
    split <;> first | rfl | (exfalso; apply hl; assumption)
  rw [this, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- The realisation integral from balls around the integrals of its scored legs: every scored leg but the
last by its full integral over the leg domain, the last by the finite part of its truncated integral. -/
theorem realisation_integral_contains {n : ℕ} {S : ℕ} (f : CurveForm n) (x : Fin n → ℝ)
    (R : Realisation) (d : ClosedFormDifferential) (hreg : R.StartRegular f x d) (Bs : List FBall) (Blast : FBall)
    {last : Leg × SheetLift} (hlast : R.scored.getLast? = some last)
    (hinit : List.Forall₂
      (fun B p => B.Contains S (∫ t in p.1.domain, f.density x d p.1 p.2 t)) Bs R.scored.dropLast)
    (hB : Blast.Contains S (finitePart fun ε : ℝ => ∫ t in
        (match last.1.shape with | .ray => Set.Icc (0 : ℝ) ε⁻¹ | _ => Set.Icc (0 : ℝ) (1 - ε)),
        f.density x d last.1 last.2 t)) :
    (FBall.add (Bs.foldl FBall.add FBall.zero) Blast).Contains S (R.integral f x d) := by
  have h := foldl_fball_add_contains (S := S)
    (fun p : Leg × SheetLift => ∫ t in p.1.domain, f.density x d p.1 p.2 t) hinit
    (A := FBall.zero) (v := 0) (FBall.zero_sound S)
  rw [zero_add] at h
  rw [Realisation.integral_eq_plain f x d R hreg, integralPlain_eq_split f x d R.scored last hlast]
  exact FBall.add_sound h hB

end realisation

/-! ## 4b. The leg integral along a chain of tube pieces -/

/-- Consecutive pieces from `s`: each starts where the previous one ended, and `t₀ ≤ t₁`. -/
def ChainFrom : ℚ → List TubePiece → Prop
  | _, [] => True
  | s, p :: rest => p.t₀ = s ∧ p.t₀ ≤ p.t₁ ∧ ChainFrom p.t₁ rest

/-- The end of the chain started at `s`. -/
def chainEnd : ℚ → List TubePiece → ℚ
  | s, [] => s
  | _, p :: rest => chainEnd p.t₁ rest

/-- One step of the leg integral: add the piece integral, carry `F'` and `F` at the piece end. -/
def legStep2? {n : ℕ} (S : ℕ) (st : Settings) (P : CurvePoly n) (R : CurveFun n) (xs : Fin n → FBall)
    (l : LegSpec n) (d : ClosedFormDifferential) (acc : Option (FBall × FBall × FBall))
    (pc : TubePiece) : Option (FBall × FBall × FBall) :=
  acc.bind fun a =>
    (pieceIntegral2? S st P R xs l pc d (a.2.1, a.2.2)).map fun b =>
      (FBall.add a.1 b.1, b.2.1, b.2.2)

/-- The leg integral along tracked pieces (the corrected `legIntegralEnclosure?`, built on
`pieceIntegral2?`): `(integral, F'(end), F(end))`. -/
def legIntegral2? {n : ℕ} (S : ℕ) (st : Settings) (P : CurvePoly n) (R : CurveFun n)
    (xs : Fin n → FBall) (l : LegSpec n) (pieces : List TubePiece) (d : ClosedFormDifferential)
    (consts : FBall × FBall) : Option (FBall × FBall × FBall) :=
  pieces.foldl (legStep2? S st P R xs l d) (some (FBall.zero, consts.1, consts.2))

theorem legFold_none {n : ℕ} (S : ℕ) (st : Settings) (P : CurvePoly n) (R : CurveFun n)
    (xs : Fin n → FBall) (l : LegSpec n) (d : ClosedFormDifferential) (ps : List TubePiece) :
    ps.foldl (legStep2? S st P R xs l d) none = none := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simpa [List.foldl_cons, legStep2?] using ih

/-- The integrand of a differential along a leg, as a function of the parameter. -/
noncomputable def legIntegrand (l : Leg) (d : ClosedFormDifferential) (fp f : ℝ → ℂ) : ℝ → ℂ :=
  fun t => integrandVal d (l.point t) (fp t) (f t) l.velocity


/-- The density of the realisation integral is the leg integrand of the lift's `F'` and `F`. -/
theorem CurveForm.density_eq_legIntegrand {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ)
    (d : ClosedFormDifferential) (l : Leg) (s : SheetLift) (t : ℝ) :
    f.density x d l s t = legIntegrand l d s.value s.phase t := by
  cases d <;> simp only [CurveForm.density, legIntegrand, integrandVal] <;> first | rfl | ring

theorem legIntegrand_continuousOn (l : Leg) (d : ClosedFormDifferential) {fp f : ℝ → ℂ}
    {s : Set ℝ} (hfp : ContinuousOn fp s) (hf : ContinuousOn f s)
    (hne : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ t ∈ s, f t ≠ 0) :
    ContinuousOn (legIntegrand l d fp f) s := by
  have hp : ContinuousOn l.point s := l.continuous_point.continuousOn
  unfold legIntegrand
  cases d with
  | phase => simp only [integrandVal]; exact hf.mul continuousOn_const
  | phaseDerivative => simp only [integrandVal]; exact hfp.mul continuousOn_const
  | phaseDerivativeMoment k =>
    simp only [integrandVal]; exact (hp.pow k).mul (hfp.mul continuousOn_const)
  | logarithmicPhaseDerivative =>
    simp only [integrandVal]
    exact hfp.mul ((hf.inv₀ (hne rfl)).mul continuousOn_const)

/-- What `pieceIntegral2?_sound` needs of the exact lift `(y, F', F)` on one piece. -/
structure PieceFacts {n : ℕ} (S : ℕ) (P : CurvePoly n) (R : CurveFun n) (x : Fin n → ℝ)
    (l : LegSpec n) (pc : TubePiece) (y fp f : ℝ → ℂ) : Prop where
  uniq : ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, ∀ y', pc.disc.Contains S y' →
    P.eval x ((l.at x).point t) y' = 0 → y' = y t
  fpc : ContinuousOn fp (Set.Icc (pc.t₀ : ℝ) pc.t₁)
  fpd : ∀ t ∈ Set.Ioo (pc.t₀ : ℝ) pc.t₁,
    HasDerivAt fp (R.value x ((l.at x).point t) (y t) * (l.at x).velocity) t
  fc : ContinuousOn f (Set.Icc (pc.t₀ : ℝ) pc.t₁)
  fd : ∀ t ∈ Set.Ioo (pc.t₀ : ℝ) pc.t₁, HasDerivAt f (fp t * (l.at x).velocity) t

/-- `PieceFacts` from an admissible lift on a piece whose open part lies in the leg interior: the closed-piece
continuity of `F'` and `F` is a hypothesis (it holds in the leg interior, and at an end where the limits exist). -/
theorem PieceFacts.of_lift_ioo {n : ℕ} {S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {l : LegSpec n}
    {s : SheetLift} (hs : f.LiftAdmissible x (l.at x) s) {pc : TubePiece}
    (hI : ∀ t ∈ Set.Ioo (pc.t₀ : ℝ) pc.t₁, t ∈ (l.at x).interior)
    (huniq : ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, ∀ y', pc.disc.Contains S y' →
      f.poly.eval x ((l.at x).point t) y' = 0 → y' = s.y t)
    (hfpc : ContinuousOn s.value (Set.Icc (pc.t₀ : ℝ) pc.t₁))
    (hfc : ContinuousOn s.phase (Set.Icc (pc.t₀ : ℝ) pc.t₁)) :
    PieceFacts S f.poly f.secondDerivative x l pc s.y s.value s.phase := by
  obtain ⟨-, -, hd1, hd2⟩ := hs
  exact ⟨huniq, hfpc, fun t ht => hd1 t (hI t ht), hfc, fun t ht => hd2 t (hI t ht)⟩

/-- `PieceFacts` from an admissible lift on a piece inside `[0,1]`: the closed-piece continuity of `F'` and
`F` is a hypothesis (it holds in the leg interior, and at an end where the limits exist). -/
theorem PieceFacts.of_lift {n : ℕ} {S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {l : LegSpec n}
    {s : SheetLift} (hs : f.LiftAdmissible x (l.at x) s) {pc : TubePiece} (h0 : 0 ≤ pc.t₀)
    (h1 : pc.t₁ ≤ 1)
    (huniq : ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, ∀ y', pc.disc.Contains S y' →
      f.poly.eval x ((l.at x).point t) y' = 0 → y' = s.y t)
    (hfpc : ContinuousOn s.value (Set.Icc (pc.t₀ : ℝ) pc.t₁))
    (hfc : ContinuousOn s.phase (Set.Icc (pc.t₀ : ℝ) pc.t₁)) :
    PieceFacts S f.poly f.secondDerivative x l pc s.y s.value s.phase :=
  PieceFacts.of_lift_ioo hs (fun t ht =>
    (l.at x).Ioo_subset_interior
      ⟨lt_of_le_of_lt (by exact_mod_cast h0) ht.1, lt_of_lt_of_le ht.2 (by exact_mod_cast h1)⟩)
    huniq hfpc hfc

/-- `PieceFacts` from an admissible lift on a piece inside the leg interior. -/
theorem PieceFacts.of_lift_interior {n : ℕ} {S : ℕ} {f : CurveForm n} {x : Fin n → ℝ}
    {l : LegSpec n} {s : SheetLift} (hs : f.LiftAdmissible x (l.at x) s) {pc : TubePiece}
    (hI : ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, t ∈ (l.at x).interior)
    (huniq : ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, ∀ y', pc.disc.Contains S y' →
      f.poly.eval x ((l.at x).point t) y' = 0 → y' = s.y t) :
    PieceFacts S f.poly f.secondDerivative x l pc s.y s.value s.phase := by
  obtain ⟨-, -, hd1, hd2⟩ := hs
  exact ⟨huniq, fun t ht => (hd1 t (hI t ht)).continuousAt.continuousWithinAt,
    fun t ht => hd1 t (hI t ⟨ht.1.le, ht.2.le⟩),
    fun t ht => (hd2 t (hI t ht)).continuousAt.continuousWithinAt,
    fun t ht => hd2 t (hI t ⟨ht.1.le, ht.2.le⟩)⟩

theorem legFold_sound {n : ℕ} {S : ℕ} (hS : 0 < S) {st : Settings} {P : CurvePoly n}
    {R : CurveFun n} {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j))
    {l : LegSpec n} {d : ClosedFormDifferential} {y fp f : ℝ → ℂ} (a : ℝ) :
    ∀ (ps : List TubePiece) (s : ℚ) (A c1 c2 : FBall) (out : FBall × FBall × FBall),
      ChainFrom s ps → (∀ pc ∈ ps, PieceFacts S P R x l pc y fp f) →
      ps.foldl (legStep2? S st P R xs l d) (some (A, c1, c2)) = some out →
      A.Contains S (∫ t in a..(s : ℝ), legIntegrand (l.at x) d fp f t) →
      IntervalIntegrable (legIntegrand (l.at x) d fp f) MeasureTheory.volume a (s : ℝ) →
      c1.Contains S (fp s) → c2.Contains S (f s) →
      out.1.Contains S (∫ t in a..(chainEnd s ps : ℝ), legIntegrand (l.at x) d fp f t) ∧
        out.2.1.Contains S (fp (chainEnd s ps)) ∧ out.2.2.Contains S (f (chainEnd s ps)) ∧
        (d = ClosedFormDifferential.logarithmicPhaseDerivative →
          ∀ pc ∈ ps, ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, f t ≠ 0) ∧
        IntervalIntegrable (legIntegrand (l.at x) d fp f) MeasureTheory.volume a
          (chainEnd s ps : ℝ) := by
  intro ps
  induction ps with
  | nil =>
    intro s A c1 c2 out _ _ hfold hA hint hc1 hc2
    obtain rfl := Option.some.inj hfold
    exact ⟨hA, hc1, hc2, fun _ pc hpc => by simp at hpc, hint⟩
  | cons pc rest ih =>
    intro s A c1 c2 out hch hf hfold hA hint hc1 hc2
    obtain ⟨h0, hle, hch'⟩ := hch
    have hpf := hf pc (List.mem_cons_self ..)
    have hstep : legStep2? S st P R xs l d (some (A, c1, c2)) pc =
        (pieceIntegral2? S st P R xs l pc d (c1, c2)).map
          fun b => (FBall.add A b.1, b.2.1, b.2.2) := rfl
    rw [List.foldl_cons, hstep] at hfold
    rcases hpi : pieceIntegral2? S st P R xs l pc d (c1, c2) with _ | b
    · rw [hpi] at hfold
      simp [legFold_none] at hfold
    · rw [hpi] at hfold
      simp only [Option.map_some] at hfold
      have e : (pc.t₀ : ℝ) = (s : ℝ) := by exact_mod_cast h0
      have hsound := pieceIntegral2?_sound hS hxs hle hpi hpf.uniq hpf.fpc hpf.fpd hpf.fc hpf.fd
        (by show c1.Contains S (fp pc.t₀); rw [e]; exact hc1)
        (by show c2.Contains S (f pc.t₀); rw [e]; exact hc2)
      obtain ⟨hI, hF1, hF0, hne⟩ := hsound
      have hle' : (pc.t₀ : ℝ) ≤ pc.t₁ := by exact_mod_cast hle
      have hcont : ContinuousOn (legIntegrand (l.at x) d fp f) (Set.Icc (pc.t₀ : ℝ) pc.t₁) :=
        legIntegrand_continuousOn _ d hpf.fpc hpf.fc hne
      have hpiece : IntervalIntegrable (legIntegrand (l.at x) d fp f) MeasureTheory.volume
          (s : ℝ) pc.t₁ := by
        rw [← e]; exact hcont.intervalIntegrable_of_Icc hle'
      have hint' := hint.trans hpiece
      have hsum : ∫ t in a..(pc.t₁ : ℝ), legIntegrand (l.at x) d fp f t =
          (∫ t in a..(s : ℝ), legIntegrand (l.at x) d fp f t) +
            ∫ t in (pc.t₀ : ℝ)..pc.t₁, legIntegrand (l.at x) d fp f t := by
        rw [e]; exact (intervalIntegral.integral_add_adjacent_intervals hint hpiece).symm
      have hA' : (FBall.add A b.1).Contains S
          (∫ t in a..(pc.t₁ : ℝ), legIntegrand (l.at x) d fp f t) := by
        rw [hsum]; exact FBall.add_sound hA hI
      obtain ⟨r1, r2, r3, r4, r5⟩ := ih pc.t₁ (FBall.add A b.1) b.2.1 b.2.2 out hch'
        (fun q hq => hf q (List.mem_cons_of_mem _ hq)) hfold hA' hint' hF1 hF0
      refine ⟨r1, r2, r3, fun hd q hq t ht => ?_, r5⟩
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact hne hd t ht
      · exact r4 hd q hq' t ht

/-- Soundness of the leg integral along a chain of tube pieces `[a, b]`: for the exact lift and its `F'`,
`F` (facts per piece), if the start constants contain `F'(a)`, `F(a)`, the output contains the integral over
`[a, b]` and `F'(b)`, `F(b)`. -/
theorem legIntegral2?_sound {n : ℕ} {S : ℕ} (hS : 0 < S) {st : Settings} {P : CurvePoly n}
    {R : CurveFun n} {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j))
    {l : LegSpec n} {d : ClosedFormDifferential} {y fp f : ℝ → ℂ} {ps : List TubePiece} {a : ℚ}
    (hch : ChainFrom a ps) (hf : ∀ pc ∈ ps, PieceFacts S P R x l pc y fp f)
    {consts : FBall × FBall} {out : FBall × FBall × FBall}
    (h : legIntegral2? S st P R xs l ps d consts = some out)
    (h1 : consts.1.Contains S (fp a)) (h2 : consts.2.Contains S (f a)) :
    out.1.Contains S (∫ t in (a : ℝ)..(chainEnd a ps : ℝ), legIntegrand (l.at x) d fp f t) ∧
      out.2.1.Contains S (fp (chainEnd a ps)) ∧ out.2.2.Contains S (f (chainEnd a ps)) ∧
      (d = ClosedFormDifferential.logarithmicPhaseDerivative →
        ∀ pc ∈ ps, ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, f t ≠ 0) := by
  have hA : (FBall.zero).Contains S
      (∫ t in (a : ℝ)..(a : ℝ), legIntegrand (l.at x) d fp f t) := by
    rw [intervalIntegral.integral_same]; exact FBall.zero_sound S
  have hint : IntervalIntegrable (legIntegrand (l.at x) d fp f) MeasureTheory.volume (a : ℝ) a := by
    rw [intervalIntegrable_iff]; simp
  obtain ⟨r1, r2, r3, r4, -⟩ := legFold_sound hS hxs (a : ℝ) ps a FBall.zero consts.1 consts.2 out
    hch hf h hA hint h1 h2
  exact ⟨r1, r2, r3, r4⟩

/-- The pieces of a tracked leg (`PiecesChain`, head `t₀ = a`, each `t₀ ≤ t₁`) form a `ChainFrom a`. -/
theorem chainFrom_of_piecesChain :
    ∀ (ps : List TubePiece) (a : ℚ), PiecesChain ps → (∀ q ∈ ps.head?, q.t₀ = a) →
      (∀ pc ∈ ps, pc.t₀ ≤ pc.t₁) → ChainFrom a ps
  | [], _, _, _, _ => trivial
  | [p], _, _, h1, h3 => ⟨h1 p rfl, h3 p (by simp), trivial⟩
  | p :: q :: r, _, ⟨hpq, hc⟩, h1, h3 =>
    ⟨h1 p rfl, h3 p (by simp), chainFrom_of_piecesChain (q :: r) p.t₁ hc
      (fun q' hq' => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq'
        subst hq'; exact hpq.symm)
      (fun pc hpc => h3 pc (List.mem_cons_of_mem _ hpc))⟩

/-- The end of the chain is the end of the last piece. -/
theorem chainEnd_of_getLast : ∀ (ps : List TubePiece) (s : ℚ) (q : TubePiece),
    ps.getLast? = some q → chainEnd s ps = q.t₁
  | [], _, _, h => by simp at h
  | [p], _, q, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h; rfl
  | p :: p' :: r, _, q, h => by
    rw [List.getLast?_cons_cons] at h
    exact chainEnd_of_getLast (p' :: r) p.t₁ q h

/-! ## 5. Folds over the legs of a route -/

theorem foldl_zip_range'_inv {α β : Type*} (step : Option β → ℕ × α → Option β)
    (Inv : ℕ → β → Prop) (hnone : ∀ i a, step none (i, a) = none) :
    ∀ (L : List α) (k : ℕ) (b b' : β),
      (∀ j (hj : j < L.length) c c', Inv (k + j) c → step (some c) (k + j, L[j]) = some c' →
        Inv (k + j + 1) c') →
      Inv k b → ((List.range' k L.length).zip L).foldl step (some b) = some b' →
      Inv (k + L.length) b' := by
  intro L
  induction L with
  | nil =>
    intro k b b' _ hb h
    simp only [List.length_nil, List.range'_zero, List.zip_nil_left, List.foldl_nil,
      Option.some.injEq] at h
    subst h; simpa using hb
  | cons a rest ih =>
    intro k b b' hstep hb h
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldl_cons] at h
    rcases hs : step (some b) (k, a) with _ | c
    · rw [hs] at h
      have : ∀ (Ls : List (ℕ × α)), Ls.foldl step none = none := by
        intro Ls
        induction Ls with
        | nil => rfl
        | cons q qs ihq => simpa [List.foldl_cons, hnone] using ihq
      rw [this] at h; exact absurd h (by simp)
    · rw [hs] at h
      have hc : Inv (k + 1) c := by
        simpa using hstep 0 (Nat.succ_pos _) b c (by simpa using hb) (by simpa using hs)
      have := ih (k + 1) c b'
        (fun j hj c₁ c₂ h1 h2 => by
          have e : k + 1 + j = k + (j + 1) := by omega
          rw [e] at h1 h2 ⊢
          exact hstep (j + 1) (Nat.succ_lt_succ hj) c₁ c₂ h1 h2)
        hc h
      have e2 : k + 1 + rest.length = k + (rest.length + 1) := by omega
      rw [e2] at this
      exact this

/-- A fold over the indexed legs preserves an invariant that every step preserves. -/
theorem foldl_zip_range_inv {α β : Type*} (L : List α) (step : Option β → ℕ × α → Option β)
    (Inv : ℕ → β → Prop) (hnone : ∀ i a, step none (i, a) = none)
    (hstep : ∀ j (hj : j < L.length) c c', Inv j c → step (some c) (j, L[j]) = some c' →
      Inv (j + 1) c')
    {b0 b1 : β} (h0 : Inv 0 b0)
    (h : ((List.range L.length).zip L).foldl step (some b0) = some b1) : Inv L.length b1 := by
  have := foldl_zip_range'_inv step Inv hnone L 0 b0 b1
    (fun j hj c c' h1 h2 => by simpa using hstep j hj c c' (by simpa using h1) (by simpa using h2))
    h0 (by rw [← List.range_eq_range']; exact h)
  simpa using this

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.periodTermValue_contains
#print axioms CatalanCore.Uniform.Decay.Machine.valueParts_contains
#print axioms CatalanCore.Uniform.Decay.Machine.periodlessPartial_contains
#print axioms CatalanCore.Uniform.Decay.Machine.rowPartial_contains
#print axioms CatalanCore.Uniform.Decay.Machine.periodless_or_dim_zero
#print axioms CatalanCore.Uniform.Decay.Machine.realisation_integral_contains
#print axioms CatalanCore.Uniform.Decay.Machine.finitePart_truncated
#print axioms CatalanCore.Uniform.Decay.Machine.integral_domain_eq_interval
#print axioms CatalanCore.Uniform.Decay.Machine.legIntegral2?_sound
#print axioms CatalanCore.Uniform.Decay.Machine.PieceFacts.of_lift
#print axioms CatalanCore.Uniform.Decay.Machine.PieceFacts.of_lift_interior
#print axioms CatalanCore.Uniform.Decay.Machine.chainFrom_of_piecesChain
#print axioms CatalanCore.Uniform.Decay.Machine.foldl_zip_range_inv
