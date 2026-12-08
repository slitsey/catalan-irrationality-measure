module

public import CatalanCore.Uniform.Decay.Machine.Eval.Assemble

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 route check: the tail facts of a last leg, extracted from the computed route check

`routeAdmissible` / `phaseCheck` run `trackIntegral?` for every differential `d`. For a tracked route `tr`
(`trackRealisation = some tr`) whose check passes, the leg `lt ∈ tr` that carries a tail `lt.tail = some (ch, tail, zr, tauS, cert)`
(only the last leg does, `TailsLast`) satisfies, for EVERY differential:

* `route_tail_chord` (a chord end, `lt.spec.shape ≠ ray`): `TailData`, `ch.valid`, `krawczykDisc` of the tail piece, the
  tail piece's bounds, and `∃ f1 f0 B0, tailBall? … d f1 f0 = some B0` together with the lift facts `hlift`, i.e.
  literally the hypotheses of `ParamDiff.chart_end_differentiableWithinAt`;
* `route_tail_ray` (an end at infinity): the same for `ParamDiff.ray_end_differentiableWithinAt`
  (`rayHand`, `tailBallRay?`, `RayCtx`).

The lift `s x` of the last leg is any family of lifts that at each `x` of the box is the last lift of a route package
`RoutePackage` (what `trackRealisation_routePackage` returns at `x`). All facts come from the computed checks
(`trackRealisation`, `phaseCheck`): no data condition, no free hypothesis. The carried balls `f1, f0` of the check are
`x`-free (`tailInput?`), the containments are per `x` (`integralFold_sound`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval

variable {n : ℕ}

/-! ### `x`-free facts of the tracker -/

/-- The `x`-free data of the chart or ray tail of a tracked leg, from the computed checks of the tracker. -/
def TailFacts (S : ℕ) (st : Settings) (c : IntrinsicSolvedCurveData n) (xs : Fin n → FBall)
    (lt : LegTrack n) : Prop :=
  ∀ ch tail zr tauS cert, lt.tail = some (ch, tail, zr, tauS, cert) →
    (lt.spec.shape ≠ LegShape.ray →
      TailData S ch lt.spec xs tail zr tauS ∧ ch.valid S st c.form xs cert tail zr tauS = true ∧
      (tail.t₀ : ℝ) < tail.t₁ ∧ (tail.t₁ : ℝ) < 1 ∧
      krawczykDisc S c.form.poly xs (lt.spec.pieceBall S xs tail.t₀ tail.t₁) tail.disc = true) ∧
    (lt.spec.shape = LegShape.ray →
      ∃ tailI, rayHand S xs ch.κ tail = some tailI ∧
        TailData S ch (LegSpec.rayChord (1 / tail.t₀)) xs tailI zr tauS ∧
        ch.valid S st (c.form.rayInverted lt.spec.start lt.spec.finish ch.κ) xs cert tailI zr tauS = true ∧
        krawczykDisc S (c.form.rayInverted lt.spec.start lt.spec.finish ch.κ).poly xs
          ((LegSpec.rayChord (1 / tail.t₀)).pieceBall S xs tailI.t₀ tailI.t₁) tailI.disc = true)

theorem trackFrom_tails {S : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings) {xs : Fin n → FBall}
    {cs : List Cluster} {RC : ℕ} {lp : Option ℕ} :
    ∀ (legs : List (LegSpec n)) (prev : Option (FBall × ClosedFormComplexExpr n)) {tr : List (LegTrack n)},
      c.trackFrom st S xs cs RC lp prev legs = some tr →
      TailsLast tr ∧ ∀ lt ∈ tr, TailFacts S st c xs lt := by
  intro legs
  induction legs with
  | nil =>
    intro prev tr h
    simp only [IntrinsicSolvedCurveData.trackFrom, Option.some.injEq] at h
    subst h
    exact ⟨trivial, by simp⟩
  | cons l rest ih =>
    intro prev tr h
    unfold IntrinsicSolvedCurveData.trackFrom at h
    obtain ⟨⟨lt0, nxt⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨tr', htr', rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨hTL', hF'⟩ := ih nxt htr'
    unfold IntrinsicSolvedCurveData.trackOne at h1
    obtain ⟨⟨init, hd⟩, -, h1⟩ := List.exists_of_findSome?_eq_some h1
    obtain ⟨pieces, dEnd, htl, hspec, hpcs, -, -, hcase⟩ := c.trackAfter_cases st h1
    have hkr := trackLeg_krawczyk_tube htl
    refine ⟨?_, ?_⟩
    · cases tr' with
      | nil => trivial
      | cons q r' =>
        refine ⟨?_, hTL'⟩
        rcases hcase with ⟨htn, -⟩ | ⟨ch, tail, zr, tauS, cert, htt, -, -, -, -, -, -, -, hlast⟩ |
          ⟨ch, tail, zr, tauS, cert, tailI, htt, -, -, -, hlast, -⟩
        · exact htn
        · exfalso
          have : rest = [] := by simpa using hlast
          subst this
          simp [IntrinsicSolvedCurveData.trackFrom] at htr'
        · exfalso
          have : rest = [] := by simpa using hlast
          subst this
          simp [IntrinsicSolvedCurveData.trackFrom] at htr'
    · intro lt hlt
      rcases List.mem_cons.1 hlt with rfl | hm
      · intro ch' tail' zr' tauS' cert' htt'
        subst hspec
        rcases hcase with ⟨htn, -⟩ | ⟨ch, tail, zr, tauS, cert, htt, hlast, -, htd, hv, h01, h1', hsh, -⟩ |
          ⟨ch, tail, zr, tauS, cert, tailI, htt, hlast, -, hsh, -, hhand, htd, hv, hk⟩
        · rw [htn] at htt'; exact absurd htt' (by simp)
        · rw [htt] at htt'
          simp only [Option.some.injEq, Prod.mk.injEq] at htt'
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := htt'
          refine ⟨fun _ => ⟨htd, hv, h01, h1', ?_⟩, fun hr => absurd hr hsh⟩
          exact hkr tail (List.mem_of_getLast? hlast)
        · rw [htt] at htt'
          simp only [Option.some.injEq, Prod.mk.injEq] at htt'
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := htt'
          exact ⟨fun hr => absurd hsh hr, fun _ => ⟨tailI, hhand, htd, hv, hk⟩⟩
      · exact hF' lt hm

theorem trackRealisation_tails {S : ℕ} {st : Settings} {c : IntrinsicSolvedCurveData n}
    {b : CertifiedParameters n} {cls : PeriodClass} {tr : List (LegTrack n)}
    (hS : S = scaleOf st.bits) (htr : c.trackRealisation st b cls = some tr) :
    TailsLast tr ∧ ∀ lt ∈ tr, TailFacts S st c (b.toBalls S) lt := by
  subst hS
  unfold IntrinsicSolvedCurveData.trackRealisation at htr
  dsimp only at htr
  split at htr
  · exact absurd htr (by simp)
  · exact trackFrom_tails c st _ _ htr

/-! ### the lift list of a route at one `x` -/

/-- What the fold needs of a lift list `ps` of the route `tr` at `x`: the exact data `trackRealisation_realises`
produces. -/
def RoutePackage (S : ℕ) (st : Settings) (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (tr : List (LegTrack n)) (x : Fin n → ℝ) (ps : List (Leg × SheetLift)) : Prop :=
  List.Forall₂ (LegLiftOk S c.form x) tr ps ∧
  List.Forall₂ (TailOk S c.form x (b.toBalls S)) tr ps ∧ RouteChain ps ∧
  ∀ p ∈ ps.head?,
    (c.form.derivativeConstant.evalBall S st.newtonIters st.taylorTerms (b.toBalls S)).Contains S (p.2.value 0) ∧
    (c.form.phaseConstant.evalBall S st.newtonIters st.taylorTerms (b.toBalls S)).Contains S (p.2.phase 0)

/-- The tracked roots of a head-free route start at `0`. -/
theorem forall₂_trackRes_zero {S : ℕ} {P : CurvePoly n} {x : Fin n → ℝ}
    {tr : List (LegTrack n)} {ys : List (ℝ → ℂ)}
    (h : List.Forall₂ (fun lt yg => ∃ y, TrackRes S P x lt.spec lt.pieces lt.startT lt.endT y ∧
        ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), yg t = y t) tr ys) (hnh : ∀ lt ∈ tr, lt.head = none) :
    List.Forall₂ (fun lt yg => ∃ y, TrackRes S P x lt.spec lt.pieces 0 lt.endT y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), yg t = y t) tr ys := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons lt yg tr' ys' hab hr ih =>
    obtain ⟨y, hy, hag⟩ := hab
    have h0 : lt.startT = 0 := LegTrack.startT_none (hnh lt (List.mem_cons_self ..))
    refine List.Forall₂.cons ⟨y, ?_, ?_⟩ (ih (fun l hl => hnh l (List.mem_cons_of_mem _ hl)))
    · rw [h0] at hy; exact hy
    · rw [h0] at hag; simpa using hag

/-- A route package exists at every `x` of the box, and (for a route without a head) its lifts are the route lifts
`routeLifts` of the tracked roots. -/
theorem trackRealisation_routePackage {c : IntrinsicSolvedCurveData n} {st : Settings} {b : CertifiedParameters n}
    {cls : PeriodClass} {tr : List (LegTrack n)} (htr : c.trackRealisation st b cls = some tr)
    (hnh : ∀ lt ∈ tr, lt.head = none) {x : Fin n → ℝ} (hx : b.Mem x) :
    ∃ (ps : List (Leg × SheetLift)) (ys : List (ℝ → ℂ)),
      RoutePackage (scaleOf st.bits) st c b tr x ps ∧
      List.Forall₂ (fun lt yg => ∃ y, TrackRes (scaleOf st.bits) c.form.poly x lt.spec lt.pieces 0 lt.endT y ∧
          ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), yg t = y t) tr ys ∧
      ps = routeLifts c.form x (tr.map LegTrack.spec) ys (c.startFprime x) (c.startF x) := by
  have hS := scaleOf_pos st.bits
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨ps, hF, hchain, hstart, hR, hsimple, hsel, ys, hys, hps, -, -, -, -, hT, hTL⟩ :=
    c.trackRealisation_realises st b cls htr hx
  refine ⟨ps, ys, ⟨hF, hT, hchain, ?_⟩, forall₂_trackRes_zero hys hnh, hps hnh⟩
  intro p hp
  obtain ⟨h1, h2⟩ := hstart p hp
  rw [h1, h2]
  exact ⟨ConstantSpec.evalBall_sound hS _ _ _ hxs, ConstantSpec.evalBall_sound hS _ _ _ hxs⟩

theorem forall₂_getLast {α β : Type*} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {a : α} {b : β},
      l1.getLast? = some a → l2.getLast? = some b → R a b
  | _, _, List.Forall₂.nil, a, b, h1, _ => by simp at h1
  | _, _, @List.Forall₂.cons _ _ _ x y l1 l2 hxy hr, a, b, h1, h2 => by
    cases l1 with
    | nil =>
      cases hr
      simp at h1 h2
      subst h1; subst h2
      exact hxy
    | cons u v =>
      cases hr with
      | cons huv hrr =>
        rename_i y' l2'
        rw [List.getLast?_cons_cons] at h1 h2
        exact forall₂_getLast (List.Forall₂.cons huv hrr) h1 h2

theorem TailsLast.getLast_of_tail {tr : List (LegTrack n)} (hTL : TailsLast tr) {lt : LegTrack n}
    (hlt : lt ∈ tr) {ch tail zr tauS cert} (h : lt.tail = some (ch, tail, zr, tauS, cert)) :
    tr.getLast? = some lt := by
  induction tr with
  | nil => simp at hlt
  | cons a r ih =>
    cases r with
    | nil =>
      simp only [List.mem_singleton] at hlt
      subst hlt
      rfl
    | cons q r' =>
      rcases List.mem_cons.1 hlt with rfl | hm
      · rw [hTL.1] at h; exact absurd h (by simp)
      · rw [List.getLast?_cons_cons]
        exact ih hTL.2 hm

/-! ### the fold at one `x`, and its `x`-free pin -/

/-- The core of both theorems: from the passed check `phaseCheck = true` the tail check of the last leg `lt` has
`x`-free carried balls `(g1, g0)` and result `B`, with per-`x` containments of the junction values of the lift `s x`. -/
theorem route_tail_core {c : IntrinsicSolvedCurveData n} {st : Settings} {b : CertifiedParameters n}
    {cls : PeriodClass} {tr : List (LegTrack n)} (htr : c.trackRealisation st b cls = some tr)
    (hx0 : ∃ x, b.Mem x) (d : ClosedFormDifferential) (hph : phaseCheck c b st cls d = true)
    {lt : LegTrack n} (hlt : lt ∈ tr) {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htl : lt.tail = some (ch, tail, zr, tauS, cert))
    (s : (Fin n → ℝ) → SheetLift)
    (hs : ∀ x, b.Mem x → ∃ ps, RoutePackage (scaleOf st.bits) st c b tr x ps ∧
      ps.getLast? = some (lt.spec.at x, s x)) :
    ∃ g1 g0 B, tailBallAny? (scaleOf st.bits) st c.form (b.toBalls (scaleOf st.bits)) lt.spec ch tail zr tauS
        cert d g1 g0 = some B ∧
      ∀ x, b.Mem x →
        LegLiftOk (scaleOf st.bits) c.form x lt (lt.spec.at x, s x) ∧
        TailOk (scaleOf st.bits) c.form x (b.toBalls (scaleOf st.bits)) lt (lt.spec.at x, s x) ∧
        g1.Contains (scaleOf st.bits) ((s x).value tail.t₁) ∧ g0.Contains (scaleOf st.bits) ((s x).phase tail.t₁) := by
  have hS := scaleOf_pos st.bits
  obtain ⟨hTL, -⟩ := trackRealisation_tails rfl htr
  have hlast : tr.getLast? = some lt := hTL.getLast_of_tail hlt htl
  unfold phaseCheck at hph
  obtain ⟨I0, hI⟩ := Option.isSome_iff_exists.1 hph
  obtain ⟨tr0, htr0, hI'⟩ := Option.bind_eq_some_iff.1 hI
  have htr0' : tr0 = tr := Option.some.inj (htr0.symm.trans htr)
  rw [htr0'] at hI'
  obtain ⟨out, hout, -⟩ := trackIntegral?_eq_some hI'
  -- per `x`: the fold's tail input and its containments
  have hper : ∀ x, b.Mem x → ∀ ps, RoutePackage (scaleOf st.bits) st c b tr x ps →
      ∃ g1 g0 B, tailInput? (scaleOf st.bits) st c (b.toBalls (scaleOf st.bits))
          (clustersOf (scaleOf st.bits) st (b.toBalls (scaleOf st.bits))
            (singularW c.form.poly c.form.secondDerivative))
          (c.startRoute cls).length d 0
          (some (FBall.zero, c.form.derivativeConstant.evalBall (scaleOf st.bits) st.newtonIters st.taylorTerms
              (b.toBalls (scaleOf st.bits)),
            c.form.phaseConstant.evalBall (scaleOf st.bits) st.newtonIters st.taylorTerms
              (b.toBalls (scaleOf st.bits)))) tr = some (g1, g0, B) ∧
        tailBallAny? (scaleOf st.bits) st c.form (b.toBalls (scaleOf st.bits)) lt.spec ch tail zr tauS cert d
          g1 g0 = some B ∧
        ∃ p, ps.getLast? = some p ∧ g1.Contains (scaleOf st.bits) (p.2.value tail.t₁) ∧
          g0.Contains (scaleOf st.bits) (p.2.phase tail.t₁) := by
    intro x hx ps ⟨hF, hT, hchain, hhead⟩
    obtain ⟨-, -, hTR⟩ := integralFold_sound hS c st b hx _ (c.startRoute cls).length d hF hT hTL 0 FBall.zero _ _ 0
      hchain hhead (FBall.zero_sound _) hout
    exact hTR lt hlt ch tail zr tauS cert htl
  obtain ⟨x0, hx0'⟩ := hx0
  obtain ⟨ps0, hpk0, hlast0⟩ := hs x0 hx0'
  obtain ⟨g1, g0, B, hin, hB, -⟩ := hper x0 hx0' ps0 hpk0
  refine ⟨g1, g0, B, hB, fun x hx => ?_⟩
  obtain ⟨ps, hpk, hlastx⟩ := hs x hx
  obtain ⟨g1', g0', B', hin', -, p, hp, hc1, hc0⟩ := hper x hx ps hpk
  obtain ⟨rfl, rfl, rfl⟩ : g1' = g1 ∧ g0' = g0 ∧ B' = B := by
    have := Option.some.inj (hin'.symm.trans hin)
    simpa using this
  have hp' : p = (lt.spec.at x, s x) := Option.some.inj (hp.symm.trans hlastx)
  subst hp'
  obtain ⟨hF, hT, -⟩ := hpk
  exact ⟨forall₂_getLast hF hlast hlastx, forall₂_getLast hT hlast hlastx, hc1, hc0⟩

/-! ### the two statements -/

/-- A CHORD end: the facts the route check certifies for the tail of the last leg `lt`, for every differential `d`,
are exactly the hypotheses of `ParamDiff.chart_end_differentiableWithinAt` (`htd`, `hvalid`, `ht01`, `ht1`, `htube`,
`hadm`, `hdisc`, `hB`, `hlift`; `hyt`, `hut`, `hvt` are the route's smoothness, not a check). -/
theorem route_tail_chord {c : IntrinsicSolvedCurveData n} {st : Settings} {b : CertifiedParameters n}
    {cls : PeriodClass} {tr : List (LegTrack n)} (htr : c.trackRealisation st b cls = some tr)
    (hx0 : ∃ x, b.Mem x) (d : ClosedFormDifferential) (hph : phaseCheck c b st cls d = true)
    {lt : LegTrack n} (hlt : lt ∈ tr) (hnhl : lt.head = none) {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htl : lt.tail = some (ch, tail, zr, tauS, cert))
    (hray : lt.spec.shape ≠ LegShape.ray) (s : (Fin n → ℝ) → SheetLift)
    (hs : ∀ x, b.Mem x → ∃ ps, RoutePackage (scaleOf st.bits) st c b tr x ps ∧
      ps.getLast? = some (lt.spec.at x, s x)) :
    TailData (scaleOf st.bits) ch lt.spec (b.toBalls (scaleOf st.bits)) tail zr tauS ∧
    ch.valid (scaleOf st.bits) st c.form (b.toBalls (scaleOf st.bits)) cert tail zr tauS = true ∧
    (tail.t₀ : ℝ) < tail.t₁ ∧ (tail.t₁ : ℝ) < 1 ∧
    krawczykDisc (scaleOf st.bits) c.form.poly (b.toBalls (scaleOf st.bits))
      (lt.spec.pieceBall (scaleOf st.bits) (b.toBalls (scaleOf st.bits)) tail.t₀ tail.t₁) tail.disc = true ∧
    (∀ x, b.Mem x → c.form.LiftAdmissible x (lt.spec.at x) (s x)) ∧
    (∀ x, b.Mem x → ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains (scaleOf st.bits) ((s x).y t)) ∧
    ∃ f1 f0 B0, tailBall? (scaleOf st.bits) st c.form (b.toBalls (scaleOf st.bits)) lt.spec ch tail zr tauS cert
        d f1 f0 = some B0 ∧
      ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), TailCtx (scaleOf st.bits) c.form x lt.spec tail yg ∧
        s x = liftOf c.form x (lt.spec.at x) yg c1 c0 ∧ f1.Contains (scaleOf st.bits) ((s x).value tail.t₁) ∧
        f0.Contains (scaleOf st.bits) ((s x).phase tail.t₁) := by
  obtain ⟨-, hTF⟩ := trackRealisation_tails rfl htr
  obtain ⟨htd, hv, h01, h1, hkr⟩ := (hTF lt hlt ch tail zr tauS cert htl).1 hray
  obtain ⟨g1, g0, B, hB, hx⟩ := route_tail_core htr hx0 d hph hlt htl s hs
  rw [tailBallAny?_chord hray] at hB
  refine ⟨htd, hv, h01, h1, hkr, fun x hxm => (hx x hxm).1.adm, ?_, g1, g0, B, hB, ?_⟩
  · intro x hxm t ht
    obtain ⟨-, hTo, -, -⟩ := hx x hxm
    obtain ⟨-, -, -, -, -, hanch⟩ := hTo.1 ch tail zr tauS cert htl |>.1 hray
    obtain ⟨yg, hp, ctx⟩ := hanch hnhl
    have hy : (s x).y = yg := congrArg SheetLift.y hp
    rw [hy]
    exact ctx.hdisc t ht
  · intro x hxm
    obtain ⟨-, hTo, hc1, hc0⟩ := hx x hxm
    obtain ⟨-, -, -, -, -, hanch⟩ := hTo.1 ch tail zr tauS cert htl |>.1 hray
    obtain ⟨yg, hp, ctx⟩ := hanch hnhl
    exact ⟨yg, _, _, ctx, hp, hc1, hc0⟩

/-- An END AT INFINITY: the facts the route check certifies for the ray tail of the last leg `lt`, for every
differential `d`, are exactly the hypotheses of `ParamDiff.ray_end_differentiableWithinAt` (`hh`, `htd`,
`hvalid`, `htube`, `hadm`, `hB`, `hlift`). -/
theorem route_tail_ray {c : IntrinsicSolvedCurveData n} {st : Settings} {b : CertifiedParameters n}
    {cls : PeriodClass} {tr : List (LegTrack n)} (htr : c.trackRealisation st b cls = some tr)
    (hx0 : ∃ x, b.Mem x) (d : ClosedFormDifferential) (hph : phaseCheck c b st cls d = true)
    {lt : LegTrack n} (hlt : lt ∈ tr) (hnhl : lt.head = none) {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htl : lt.tail = some (ch, tail, zr, tauS, cert))
    (hr : lt.spec.shape = LegShape.ray) (s : (Fin n → ℝ) → SheetLift)
    (hs : ∀ x, b.Mem x → ∃ ps, RoutePackage (scaleOf st.bits) st c b tr x ps ∧
      ps.getLast? = some (lt.spec.at x, s x)) :
    ∃ tailI, rayHand (scaleOf st.bits) (b.toBalls (scaleOf st.bits)) ch.κ tail = some tailI ∧
    TailData (scaleOf st.bits) ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls (scaleOf st.bits)) tailI zr tauS ∧
    ch.valid (scaleOf st.bits) st (c.form.rayInverted lt.spec.start lt.spec.finish ch.κ)
      (b.toBalls (scaleOf st.bits)) cert tailI zr tauS = true ∧
    krawczykDisc (scaleOf st.bits) (c.form.rayInverted lt.spec.start lt.spec.finish ch.κ).poly
      (b.toBalls (scaleOf st.bits))
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall (scaleOf st.bits) (b.toBalls (scaleOf st.bits))
        tailI.t₀ tailI.t₁) tailI.disc = true ∧
    (∀ x, b.Mem x → c.form.LiftAdmissible x (lt.spec.at x) (s x)) ∧
    ∃ f1 f0 B0, tailBallRay? (scaleOf st.bits) st c.form (b.toBalls (scaleOf st.bits)) lt.spec ch tail zr tauS cert
        d f1 f0 = some B0 ∧
      ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), RayCtx (scaleOf st.bits) c.form x lt.spec tail yg ∧
        s x = liftOf c.form x (lt.spec.at x) yg c1 c0 ∧ f1.Contains (scaleOf st.bits) ((s x).value tail.t₁) ∧
        f0.Contains (scaleOf st.bits) ((s x).phase tail.t₁) := by
  obtain ⟨-, hTF⟩ := trackRealisation_tails rfl htr
  obtain ⟨tailI, hh, htd, hv, hkr⟩ := (hTF lt hlt ch tail zr tauS cert htl).2 hr
  obtain ⟨g1, g0, B, hB, hx⟩ := route_tail_core htr hx0 d hph hlt htl s hs
  rw [tailBallAny?_ray hr] at hB
  refine ⟨tailI, hh, htd, hv, hkr, fun x hxm => (hx x hxm).1.adm, g1, g0, B, hB, ?_⟩
  intro x hxm
  obtain ⟨-, hTo, hc1, hc0⟩ := hx x hxm
  obtain ⟨tailI', -, -, -, yg, hp, ctx⟩ := hTo.1 ch tail zr tauS cert htl |>.2 hr
  exact ⟨yg, _, _, ctx, hp, hc1, hc0⟩

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.trackFrom_tails
#print axioms CatalanCore.Uniform.Decay.Machine.trackRealisation_routePackage
#print axioms CatalanCore.Uniform.Decay.Machine.route_tail_core
#print axioms CatalanCore.Uniform.Decay.Machine.route_tail_chord
#print axioms CatalanCore.Uniform.Decay.Machine.route_tail_ray
