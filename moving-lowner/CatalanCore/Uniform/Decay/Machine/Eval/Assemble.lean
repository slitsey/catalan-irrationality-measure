module

public import CatalanCore.Uniform.Decay.Machine.Period
public import CatalanCore.Uniform.Decay.Machine.Eval.Chart
public import CatalanCore.Uniform.Decay.Machine.Eval.Route
public import CatalanCore.Uniform.Decay.Machine.Eval.Pi
public import CatalanCore.Uniform.Decay.Machine.Eval.RowAlg
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTail
public import CatalanCore.Uniform.Decay.Machine.Eval.RoutePiece
public import CatalanCore.Uniform.Decay.Machine.Eval.RowSound
public import CatalanCore.Uniform.Decay.Machine.Eval.RouteLift
public import CatalanCore.Uniform.Decay.Machine.Eval.TailWire
public import CatalanCore.Uniform.Decay.Machine.Eval.TailWireLog
public import CatalanCore.Uniform.Decay.Machine.Eval.TailWireRay
public import CatalanCore.Uniform.Decay.Machine.Eval.RayGlue
public import CatalanCore.Uniform.Decay.Machine.Eval.TrackHead
public import CatalanCore.Uniform.Decay.Machine.Eval.TrackHeadLift
public import CatalanCore.Uniform.Decay.Machine.Eval.StartBranch

@[expose] public section

/-!# DF05 restated: the computed route, enclosures of values and rows (PERIOD-SPEC §3.8, §9, §10.3)

`trackRealisation` is the computed route check; `routeAdmissible` is real (no longer abstains on period
terms); `valueEnclosureOf` / `rowEnclosureOf` are the general route.

What the Lean does and does not do yet (recorded in NOTES-restate.md):
* tube pieces: integrated by Taylor models (`pieceIntegral2?`, RoutePiece);
* end tails: the chart machinery is written for the integrand `F'' ∂_τ z`; a tail of a differential that
  needs a primitive of `F''` (the by-parts reductions of `ReduceLink`/`ReducePhase`) abstains (`none`);
* start charts (reversed tail, OQ-1 alternative A): a scored leg that starts inside a cluster disc
  abstains;
* partials of a period term abstain (`ok = false`). The chart-end derivative integrand is `chartDeriv?` of
  `ChartDeriv.lean` (D131, with soundness); it is not wired here. The derivative of the realisation
  integral (T18 core, `Period/Diff`) is proved; the partials of period rows are simply not yet computed.
An abstention is `ok = false`, never an admission.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormDifferential ClosedFormComponent ClosedFormComplexPolynomial
   ClosedFormScalarExpr)
open CatalanCore.Uniform.Decay.Machine.Eval
open MeasureTheory

/-! ## Small balls -/


/-- A start constant on balls: `expr + (piRe + i piIm) π`. -/
def ConstantSpec.evalBall {n : ℕ} (S k N : ℕ) (c : ConstantSpec n) (xs : Fin n → FBall) : FBall :=
  FBall.add (c.expr.evalBall S xs)
    (FBall.mul S (FBall.add (FBall.ofFrac S c.piRe.num c.piRe.den)
      (fballMulI (FBall.ofFrac S c.piIm.num c.piIm.den))) (piBall S k N))

/-! ## The computed route (D054, D115) -/

/-- Syntactic equality of closed-form complex numbers (a computed check; sound for `cpt`). -/
def exprEqB {n : ℕ} (a b : ClosedFormComplexExpr n) : Bool :=
  decide (a.realPart = b.realPart) && decide (a.imagPart = b.imagPart)

theorem cpt_of_exprEqB {n : ℕ} {a b : ClosedFormComplexExpr n} (h : exprEqB a b = true) (x : Fin n → ℝ) :
    cpt x a = cpt x b := by
  simp only [exprEqB, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [cpt, h.1, h.2]

/-- The first piece starts at `t = 0`. -/
def piecesStartAtZero (ps : List TubePiece) : Bool :=
  match ps.head? with
  | some p => decide (p.t₀ = 0)
  | none => false

/-- The last piece ends at the rational `e`. -/
def piecesEndAt (ps : List TubePiece) (e : ℚ) : Bool :=
  match ps.getLast? with
  | some q => decide (q.t₁ = e)
  | none => false

/-- `den F''` is certified nonzero over (box × piece × tracked disc), on every piece. -/
def piecesDenOk {n : ℕ} (S : ℕ) (R : CurveFun n) (xs : Fin n → FBall) (l : LegSpec n)
    (ps : List TubePiece) : Bool :=
  ps.all fun pc => (R.evalBall? S xs (l.pieceBall S xs pc.t₀ pc.t₁) pc.disc).isSome

def LegSpec.isRay {n : ℕ} (l : LegSpec n) : Bool :=
  match l.shape with
  | .ray => true
  | _ => false

/-- The start candidates of a leg (PERIOD-SPEC §10.1): the disc or selector the first tube piece starts from, and
the head data `hd = some (W, τ*)` when the leg starts at an integrable branch end. After a previous leg: the
previous end disc. The first leg: when the first tube node is `0` (a regular start) the start place's selector;
when it is `> 0` (the start lies in a cluster disc) one candidate per disc `W` of the root cover of `Q(0, ·)` of the
start chart, started from the hand-off ball `y0 + τ*^k W` of the REVERSED leg (`τ*` at the node). -/
def IntrinsicSolvedCurveData.trackInit {n : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings) (S : ℕ)
    (xs : Fin n → FBall) (cs : List Cluster) (RC : ℕ) (l : LegSpec n)
    (prev : Option (FBall × ClosedFormComplexExpr n)) :
    List ((FBall ⊕ PlaceSelector n) × Option (FBall × FBall)) :=
  match prev with
  | some (d, fin) => if exprEqB fin l.start then [(.inl d, none)] else []
  | none =>
    match legTubeBounds S cs RC xs l with
    | none => []
    | some (ts, _) =>
      if ts = 0 then
        match c.placeFinite? c.marking.startPlace with
        | some s =>
          if exprEqB s l.start then
            ((c.placeSelector c.marking.startPlace).map fun sel =>
              ((.inr sel : FBall ⊕ PlaceSelector n), (none : Option (FBall × FBall)))).toList
          else []
        | none => []
      else
        match c.endChart l c.marking.startPlace 0 with
        | none => []
        | some ch =>
          match ch.tauStar? S l.rev xs (1 - ts) with
          | none => []
          | some tauS =>
            let Q0 := ((ch.curve c.form.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.atTauZero
            let rc := RootCover.generate S st Q0 xs FBall.zero
            (List.finRange Q0.deg).map fun i =>
              ((.inl (ch.handoffBall S xs tauS (rc.discs i)) : FBall ⊕ PlaceSelector n),
                some (rc.discs i, tauS))

/-- The ray end of the last leg (the end at infinity): the last piece `[Ta, T₁]` is the hand-off, the chart is the
finite chord chart `atInfinity` of the inverted curve with the parameters `κ, y0, e, k` of the marking's chart `ch0`
of the end. Only the computed checks are used (hand-off disc `rayHand`, chart validity, Krawczyk on the inverted
curve), so the chart parameters need no further connection to the place. -/
def IntrinsicSolvedCurveData.rayTail {n : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings) (S : ℕ)
    (xs : Fin n → FBall) (l : LegSpec n) (pieces : List TubePiece) (p : ℕ) (ch0 : EndChart n)
    (head : Option (EndChart n × TubePiece × FBall × FBall × PrincipalCert n)) : Option (LegTrack n) :=
  match pieces.getLast? with
  | none => none
  | some tail =>
    (rayHand S xs ch0.κ tail).bind fun tailI =>
      ((EndChart.atInfinity ch0.κ ch0.y0 (1 / tail.t₀) ch0.e ch0.k).tauStar? S
          (LegSpec.rayChord (1 / tail.t₀)) xs tailI.t₁).bind fun tauS =>
        if (EndChart.atInfinity ch0.κ ch0.y0 (1 / tail.t₀) ch0.e ch0.k).valid S st
              (c.form.rayInverted l.start l.finish ch0.κ) xs (c.form.principalCerts p) tailI
              ((LegSpec.rayChord (1 / tail.t₀)).pieceBall S xs tailI.t₁ 1) tauS &&
            krawczykDisc S (c.form.rayInverted l.start l.finish ch0.κ).poly xs
              ((LegSpec.rayChord (1 / tail.t₀)).pieceBall S xs tailI.t₀ tailI.t₁) tailI.disc then
          some ⟨l, pieces, some (EndChart.atInfinity ch0.κ ch0.y0 (1 / tail.t₀) ch0.e ch0.k, tail,
            (LegSpec.rayChord (1 / tail.t₀)).pieceBall S xs tailI.t₁ 1, tauS, c.form.principalCerts p), head⟩
        else none

/-- The checks of an integrable start (PERIOD-SPEC §10.1 OQ-1): the marking's chart `ch` at the start place, run on
the REVERSED leg `l.rev` at the head piece `hp = [t₀, t₁]` (`hp.rev = [1 - t₁, 1 - t₀]`), is valid and its integrand
has pole order `0`; the head piece is a proper piece of `(0, 1]`; the reversed piece holds exactly one root over
the hand-off (`krawczykDisc`); the start enclosure exists; and the start ordinate is exact (the start selector is
`.exact`, so its root is the limit `y0`).

Why `.exact` only (PERIOD-SPEC R3, §3 line 68, and §10.1): the marking selects the start root by a `PlaceSelector`;
`near c` and `ordinal` select among the `m` roots of `P(a, ·)` that `RootCover.check` separates into `m` pairwise
disjoint discs, which is impossible at a branch point (two roots coincide there); R3 provides `exact y0` precisely
for a place that may be a branch point (`P(a, y0) = 0` as a polynomial identity, checked by `vanishesAt`). The
integrable branch ends of §10.1 are these places, so a start at one is always an `.exact` start; a `near`/`ordinal`
start is a regular start (simple root, `startSimple`), tracked from `t = 0` with no head. -/
def IntrinsicSolvedCurveData.headOK {n : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings) (S : ℕ)
    (xs : Fin n → FBall) (l : LegSpec n) (ch : EndChart n) (cert : PrincipalCert n) (hp : TubePiece)
    (zr tauS : FBall) : Bool :=
  decide ((0 : ℚ) < hp.t₀ ∧ hp.t₀ < hp.t₁ ∧ hp.t₁ ≤ 1) &&
  ch.valid S st c.form xs cert hp.rev zr tauS &&
  decide (ch.poleOrder c.form.secondDerivative = 0) && ch.exactOrdinate &&
  krawczykDisc S c.form.poly xs (l.rev.pieceBall S xs hp.rev.t₀ hp.rev.t₁) hp.rev.disc &&
  (startTailEnclosure? S st c.form xs hp zr tauS ch .phaseDerivative cert).isSome &&
  c.startSideOK S st xs l ch hp.rev tauS

/-- The start check of a tracked leg (PERIOD-SPEC §10.1 `startOK`, D201; an integrable start is an `.exact` start,
see `headOK`): a regular start (`hd = none`: the first
piece starts at `t = 0`, on the start selector's disc cover), or an integrable end place (`hd = some (W, τ*₀)`: the
first piece is the head piece, `τ*` is the one the candidate was built with, `W` is the disc the validity check
`wDisc?` selects, and `headOK`). Returns the head data of the tracked leg. -/
def IntrinsicSolvedCurveData.startOK {n : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings) (S : ℕ)
    (xs : Fin n → FBall) (l : LegSpec n) (pieces : List TubePiece) (hd : Option (FBall × FBall)) :
    Option (Option (EndChart n × TubePiece × FBall × FBall × PrincipalCert n)) :=
  match hd with
  | none => if piecesStartAtZero pieces then some none else none
  | some (W, tauS₀) =>
    (c.endChart l c.marking.startPlace 0).bind fun ch =>
    pieces.head?.bind fun hp =>
    (ch.tauStar? S l.rev xs (1 - hp.t₀)).bind fun tauS =>
      let zr := l.rev.pieceBall S xs (1 - hp.t₀) 1
      let cert := c.form.principalCerts c.marking.startPlace
      if fballEq tauS tauS₀ &&
          (match ch.wDisc? S st c.form xs hp.rev tauS with | some W' => fballEq W' W | none => false) &&
          c.headOK st S xs l ch cert hp zr tauS then
        some (some (ch, hp, zr, tauS, cert))
      else none

/-- The leg after its start is fixed: tracking, the computed checks (the start `startOK`, `den F''`), and the end. -/
def IntrinsicSolvedCurveData.trackAfter {n : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings) (S : ℕ)
    (xs : Fin n → FBall) (cs : List Cluster) (RC : ℕ) (lastPlace? : Option ℕ) (isLast : Bool)
    (l : LegSpec n) (init : FBall ⊕ PlaceSelector n) (hd : Option (FBall × FBall)) :
    Option (LegTrack n × Option (FBall × ClosedFormComplexExpr n)) :=
    (trackLeg S st c.form.poly xs cs RC l init).bind fun (pieces, dEnd) =>
      (c.startOK st S xs l pieces hd).bind fun head =>
      if !(piecesDenOk S c.form.secondDerivative xs l pieces) then none else
      let chart? : Option (ℕ × EndChart n) :=
        if isLast then lastPlace?.bind fun p => (c.endChart l p 1).map (p, ·) else none
      match chart? with
      | none =>
        if piecesEndAt pieces 1 && !l.isRay then
          some (⟨l, pieces, none, head⟩, some (dEnd, l.finish))
        else none
      | some (p, ch) =>
        if l.isRay then (c.rayTail st S xs l pieces p ch head).map fun lt => (lt, none) else
        match pieces.getLast? with
        | none => none
        | some tail =>
          let zr := l.pieceBall S xs tail.t₁ 1
          match ch.tauStar? S l xs tail.t₁ with
          | none => none
          | some tauS =>
            if decide (tail.t₀ < tail.t₁ ∧ tail.t₁ < 1) &&
                ch.valid S st c.form xs (c.form.principalCerts p) tail zr tauS then
              some (⟨l, pieces, some (ch, tail, zr, tauS, c.form.principalCerts p), head⟩, none)
            else none

/-- One leg of the tracked route: the start candidates (`trackInit`), the first that tracks and passes every
check of `trackAfter`. -/
def IntrinsicSolvedCurveData.trackOne {n : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings) (S : ℕ)
    (xs : Fin n → FBall) (cs : List Cluster) (RC : ℕ) (lastPlace? : Option ℕ) (isLast : Bool)
    (prev : Option (FBall × ClosedFormComplexExpr n)) (l : LegSpec n) :
    Option (LegTrack n × Option (FBall × ClosedFormComplexExpr n)) :=
  (c.trackInit st S xs cs RC l prev).findSome? fun (init, hd) =>
    c.trackAfter st S xs cs RC lastPlace? isLast l init hd

/-- The legs in order, each continuing from the previous end. -/
def IntrinsicSolvedCurveData.trackFrom {n : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings) (S : ℕ)
    (xs : Fin n → FBall) (cs : List Cluster) (RC : ℕ) (lastPlace? : Option ℕ) :
    Option (FBall × ClosedFormComplexExpr n) → List (LegSpec n) → Option (List (LegTrack n))
  | _, [] => some []
  | prev, l :: rest =>
    (c.trackOne st S xs cs RC lastPlace? rest.isEmpty prev l).bind fun (lt, nxt) =>
      (c.trackFrom st S xs cs RC lastPlace? nxt rest).map (lt :: ·)

/-- The tracked route of a class (D054, §10.12.4): the start-route prefix, then the class's legs, chained by
the previous end disc. `none` abstains: a leg that starts in a cluster disc (no start chart), a chart on a
non-final leg, a ray, a leg whose `den F''` is not certified nonzero, a broken chain. -/

def IntrinsicSolvedCurveData.trackRealisation {n : ℕ} (st : Settings) (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (cls : PeriodClass) : Option (List (LegTrack n)) :=
  let S := scaleOf st.bits
  let xs := b.toBalls S
  let P := c.form.poly
  let W := singularW P c.form.secondDerivative
  let cs := clustersOf S st xs W
  let RC := cauchyStart S (zCoeffBalls S W xs)
  let r := LegChoice.clearanceQ c b
  let legs := c.startRoute cls ++ c.legSpecs r cls
  -- the last leg ends at the final place of the class; `endChart` is `none` there when the end is regular, and
  -- a singular finite end carries a chart, and so does an end at infinity of a ray (`rayTail`)
  let lastPlace? : Option ℕ := match cls with
    | .relative _ b _ => some b
    | .absolute a _ => some a
  if !clusterCover.check S xs W cs then none else
  c.trackFrom st S xs cs RC lastPlace? none legs


/-- Bridge: the computed `startSimple` check discharges pw-lift's `StartRootUnique` (the `hsel` of
`realisation_unique`) at every `x` of the box. -/
theorem IntrinsicSolvedCurveData.startRootUnique_of_startSimple {n : ℕ} (st : Settings)
    (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (h : c.startSimple st (b.toBalls (scaleOf st.bits)) = true) {x : Fin n → ℝ} (hx : b.Mem x) :
    c.StartRootUnique x := by
  obtain ⟨pl, z₀', hpl, hz, huniq⟩ := c.startSimple_unique st b h hx
  intro z₀ y₁ y₂ sel hb hs h1 h2
  have hb' : pl.base.atPoint x = some z₀ := by
    simpa [IntrinsicSolvedCurveData.baseAt, hpl] using hb
  have hz' : pl.base.atPoint x = some z₀' := hz
  have hzz : z₀ = z₀' := Option.some.inj (hb'.symm.trans hz')
  have hsel : sel = pl.selector := by
    simp [IntrinsicSolvedCurveData.placeSelector, hpl] at hs
    exact hs.symm
  subst hzz; subst hsel
  exact huniq y₁ y₂ h1 h2

/-! ## T24 / T30: the tracked (chartless) route realises -/

theorem LegSpec.point_one {n : ℕ} (l : LegSpec n) (x : Fin n → ℝ) (h : l.shape ≠ LegShape.ray) :
    (l.at x).point 1 = cpt x l.finish := by
  rcases hs : l.shape with _ | _ | _
  · simp [LegSpec.at, Leg.point, hs]
  · exact absurd hs h
  · simp [LegSpec.at, Leg.point, hs]

theorem piecesDenOk_sound {n S : ℕ} (hS : 0 < S) {R : CurveFun n} {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {l : LegSpec n} {ps : List TubePiece}
    (h : piecesDenOk S R xs l ps = true) {y : ℝ → ℂ}
    (hdisc : ∀ pc ∈ ps, ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, pc.disc.Contains S (y t)) :
    ∀ pc ∈ ps, ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, R.den.eval x ((l.at x).point t) (y t) ≠ 0 := by
  intro pc hpc t ht
  have h1 := List.all_eq_true.1 h pc hpc
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h1
  exact (R.evalBall?_sound hS hxs (l.pieceBall_sound hS hxs pc.t₀ pc.t₁ ht) (hdisc pc hpc t ht) hr).1

theorem EndChart.tauStar?_shape {n S : ℕ} {ch : EndChart n} {l : LegSpec n} {xs : Fin n → FBall} {t₁ : ℚ}
    {tauS : FBall} (h : ch.tauStar? S l xs t₁ = some tauS) : l.shape ≠ LegShape.ray := by
  unfold EndChart.tauStar? at h
  by_cases hg : ch.tauGuard l = true
  · intro hr
    simp [EndChart.tauGuard, hr] at hg
  · rw [if_neg hg] at h
    exact absurd h (by simp)

theorem LegSpec.isRay_iff {n : ℕ} (l : LegSpec n) : l.isRay = true ↔ l.shape = LegShape.ray := by
  unfold LegSpec.isRay
  cases l.shape <;> simp

/-- What a successful `rayTail` gives. -/
theorem IntrinsicSolvedCurveData.rayTail_spec {n S : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings)
    {xs : Fin n → FBall} {l : LegSpec n} {pieces : List TubePiece} {p : ℕ} {ch0 : EndChart n} {lt : LegTrack n}
    {head : Option (EndChart n × TubePiece × FBall × FBall × PrincipalCert n)}
    (h : c.rayTail st S xs l pieces p ch0 head = some lt) :
    lt.spec = l ∧ lt.pieces = pieces ∧ lt.head = head ∧
      ∃ ch tail zr tauS cert tailI, lt.tail = some (ch, tail, zr, tauS, cert) ∧ pieces.getLast? = some tail ∧
        rayHand S xs ch.κ tail = some tailI ∧
        TailData S ch (LegSpec.rayChord (1 / tail.t₀)) xs tailI zr tauS ∧
        ch.valid S st (c.form.rayInverted l.start l.finish ch.κ) xs cert tailI zr tauS = true ∧
        krawczykDisc S (c.form.rayInverted l.start l.finish ch.κ).poly xs
          ((LegSpec.rayChord (1 / tail.t₀)).pieceBall S xs tailI.t₀ tailI.t₁) tailI.disc = true := by
  unfold IntrinsicSolvedCurveData.rayTail at h
  rcases hg : pieces.getLast? with _ | tail
  · rw [hg] at h; exact absurd h (by simp)
  · rw [hg] at h
    dsimp only at h
    obtain ⟨tailI, hh, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨tauS, htau, h⟩ := Option.bind_eq_some_iff.1 h
    by_cases hc : ((EndChart.atInfinity ch0.κ ch0.y0 (1 / tail.t₀) ch0.e ch0.k).valid S st
              (c.form.rayInverted l.start l.finish ch0.κ) xs (c.form.principalCerts p) tailI
              ((LegSpec.rayChord (1 / tail.t₀)).pieceBall S xs tailI.t₁ 1) tauS &&
            krawczykDisc S (c.form.rayInverted l.start l.finish ch0.κ).poly xs
              ((LegSpec.rayChord (1 / tail.t₀)).pieceBall S xs tailI.t₀ tailI.t₁) tailI.disc) = true
    · rw [if_pos hc] at h
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, rfl, rfl, _, tail, _, tauS, _, tailI, rfl, rfl, hh, ⟨rfl, htau⟩, hc.1, hc.2⟩
    · rw [if_neg hc] at h
      exact absurd h (by simp)

/-- What a successful `trackAfter` gives, for any `lastPlace?`: the tube pieces, the start check (`startOK`, whose
result is the head), and either a chartless end at `t = 1`, or the chart tail data of a chord end (the last piece is
the tail's tube piece, the leg is the last one), or the hand-off data of a ray end. -/
theorem IntrinsicSolvedCurveData.trackAfter_cases {n S : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings)
    {xs : Fin n → FBall} {cs : List Cluster} {RC : ℕ} {lp : Option ℕ} {isLast : Bool} {l : LegSpec n}
    {init : FBall ⊕ PlaceSelector n} {hd : Option (FBall × FBall)} {lt : LegTrack n}
    {nxt : Option (FBall × ClosedFormComplexExpr n)}
    (h : c.trackAfter st S xs cs RC lp isLast l init hd = some (lt, nxt)) :
    ∃ pieces dEnd, trackLeg S st c.form.poly xs cs RC l init = some (pieces, dEnd) ∧
      lt.spec = l ∧ lt.pieces = pieces ∧ c.startOK st S xs l pieces hd = some lt.head ∧
      piecesDenOk S c.form.secondDerivative xs l pieces = true ∧
      ((lt.tail = none ∧ piecesEndAt pieces 1 = true ∧ l.shape ≠ LegShape.ray ∧
          nxt = some (dEnd, l.finish)) ∨
        (∃ ch tail zr tauS cert, lt.tail = some (ch, tail, zr, tauS, cert) ∧ pieces.getLast? = some tail ∧
          nxt = none ∧ TailData S ch l xs tail zr tauS ∧ ch.valid S st c.form xs cert tail zr tauS = true ∧
          (tail.t₀ : ℝ) < tail.t₁ ∧ (tail.t₁ : ℝ) < 1 ∧ l.shape ≠ LegShape.ray ∧ isLast = true) ∨
        (∃ ch tail zr tauS cert tailI, lt.tail = some (ch, tail, zr, tauS, cert) ∧ pieces.getLast? = some tail ∧
          nxt = none ∧ l.shape = LegShape.ray ∧ isLast = true ∧ rayHand S xs ch.κ tail = some tailI ∧
          TailData S ch (LegSpec.rayChord (1 / tail.t₀)) xs tailI zr tauS ∧
          ch.valid S st (c.form.rayInverted l.start l.finish ch.κ) xs cert tailI zr tauS = true ∧
          krawczykDisc S (c.form.rayInverted l.start l.finish ch.κ).poly xs
            ((LegSpec.rayChord (1 / tail.t₀)).pieceBall S xs tailI.t₀ tailI.t₁) tailI.disc = true)) := by
  unfold IntrinsicSolvedCurveData.trackAfter at h
  obtain ⟨⟨pieces, dEnd⟩, htl, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  obtain ⟨head, hhs, h⟩ := Option.bind_eq_some_iff.1 h
  by_cases hok : (!(piecesDenOk S c.form.secondDerivative xs l pieces)) = true
  · rw [if_pos hok] at h
    exact absurd h (by simp)
  · rw [if_neg hok] at h
    have hab : piecesDenOk S c.form.secondDerivative xs l pieces = true := by
      revert hok
      cases piecesDenOk S c.form.secondDerivative xs l pieces <;> simp
    split at h
    · rename_i hchart
      by_cases he : (piecesEndAt pieces 1 && !l.isRay) = true
      · rw [if_pos he] at h
        obtain ⟨hlt, hnx⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [Bool.and_eq_true] at he
        refine ⟨pieces, dEnd, htl, by rw [← hlt], by rw [← hlt], by rw [← hlt]; exact hhs, hab,
          Or.inl ⟨by rw [← hlt], he.1, ?_, hnx.symm⟩⟩
        intro hr
        have : l.isRay = true := by simp [LegSpec.isRay, hr]
        have h2 := he.2
        rw [this] at h2
        simp at h2
      · rw [if_neg he] at h
        exact absurd h (by simp)
    · rename_i p ch hchart
      have hlastT : isLast = true := by
        by_contra hn
        simp [hn] at hchart
      by_cases hr : l.isRay = true
      · rw [if_pos hr] at h
        obtain ⟨lt', hlt', hh⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨hl1, hl2⟩ := Prod.mk.inj hh
        subst hl1
        obtain ⟨hs1, hs2, hs3, ch', tail, zr, tauS, cert, tailI, htt, hlast, hhand, htd, hv, hk⟩ :=
          c.rayTail_spec st hlt'
        refine ⟨pieces, dEnd, htl, hs1, hs2, by rw [hs3]; exact hhs, hab, Or.inr (Or.inr ⟨ch', tail, zr, tauS, cert,
          tailI, htt, hlast, hl2.symm, (LegSpec.isRay_iff l).1 hr, hlastT, ?_⟩)⟩
        subst hs1
        exact ⟨hhand, htd, hv, hk⟩
      · rw [if_neg hr] at h
        split at h
        · exact absurd h (by simp)
        · rename_i tail hlastp
          split at h
          · exact absurd h (by simp)
          · rename_i tauS htau
            by_cases hc : (decide ((tail.t₀ : ℚ) < tail.t₁ ∧ tail.t₁ < 1) &&
                ch.valid S st c.form xs (c.form.principalCerts p) tail (l.pieceBall S xs tail.t₁ 1) tauS) = true
            · rw [if_pos hc] at h
              obtain ⟨hlt, hnx⟩ := Prod.mk.inj (Option.some.inj h)
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              refine ⟨pieces, dEnd, htl, by rw [← hlt], by rw [← hlt], by rw [← hlt]; exact hhs, hab,
                Or.inr (Or.inl ⟨ch, tail, _, tauS, c.form.principalCerts p, by rw [← hlt], hlastp, hnx.symm,
                  ⟨rfl, htau⟩, hc.2, by exact_mod_cast hc.1.1, by exact_mod_cast hc.1.2,
                  EndChart.tauStar?_shape htau, hlastT⟩)⟩
            · rw [if_neg hc] at h
              exact absurd h (by simp)

theorem fballEq_eq {a b : FBall} (h : fballEq a b = true) : a = b := by
  unfold fballEq at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases a; cases b; simp_all

/-- The start candidates of a leg are of three kinds: the previous end disc, the start selector (a regular start), or
the hand-off ball of the start chart over a root-cover disc (an integrable start). -/
theorem IntrinsicSolvedCurveData.trackInit_mem {n S : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings)
    {xs : Fin n → FBall} {cs : List Cluster} {RC : ℕ} {l : LegSpec n}
    {prev : Option (FBall × ClosedFormComplexExpr n)} {init : FBall ⊕ PlaceSelector n}
    {hd : Option (FBall × FBall)} (h : (init, hd) ∈ c.trackInit st S xs cs RC l prev) :
    (∃ d fin, prev = some (d, fin) ∧ exprEqB fin l.start = true ∧ init = .inl d ∧ hd = none) ∨
    (prev = none ∧ ∃ s sel, c.placeFinite? c.marking.startPlace = some s ∧ exprEqB s l.start = true ∧
      c.placeSelector c.marking.startPlace = some sel ∧ init = .inr sel ∧ hd = none) ∨
    (prev = none ∧ ∃ W tauS ch, hd = some (W, tauS) ∧ c.endChart l c.marking.startPlace 0 = some ch ∧
      init = .inl (ch.handoffBall S xs tauS W)) := by
  unfold IntrinsicSolvedCurveData.trackInit at h
  rcases prev with _ | ⟨d, fin⟩
  · dsimp only at h
    rcases hb : legTubeBounds S cs RC xs l with _ | ⟨ts, te⟩
    · rw [hb] at h; simp at h
    · rw [hb] at h
      dsimp only at h
      by_cases hts : ts = 0
      · rw [if_pos hts] at h
        rcases hpf : c.placeFinite? c.marking.startPlace with _ | s
        · rw [hpf] at h; simp at h
        · rw [hpf] at h
          dsimp only at h
          by_cases he : exprEqB s l.start = true
          · rw [if_pos he] at h
            rcases hsel : c.placeSelector c.marking.startPlace with _ | sel
            · rw [hsel] at h; simp at h
            · rw [hsel] at h
              simp only [Option.map_some, Option.toList_some, List.mem_singleton, Prod.mk.injEq] at h
              exact Or.inr (Or.inl ⟨rfl, s, sel, rfl, he, rfl, h.1, h.2⟩)
          · rw [if_neg he] at h; simp at h
      · rw [if_neg hts] at h
        rcases hch : c.endChart l c.marking.startPlace 0 with _ | ch
        · rw [hch] at h; simp at h
        · rw [hch] at h
          dsimp only at h
          rcases ht : ch.tauStar? S l.rev xs (1 - ts) with _ | tauS
          · rw [ht] at h; simp at h
          · rw [ht] at h
            dsimp only at h
            obtain ⟨i, -, hi⟩ := List.mem_map.1 h
            simp only [Prod.mk.injEq] at hi
            exact Or.inr (Or.inr ⟨rfl, _, tauS, ch, hi.2.symm, rfl, hi.1.symm⟩)
  · dsimp only at h
    by_cases he : exprEqB fin l.start = true
    · rw [if_pos he] at h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      exact Or.inl ⟨d, fin, rfl, he, h.1, h.2⟩
    · rw [if_neg he] at h; simp at h

/-- The `x`-free end facts of a tracked leg, from the computed checks of the tracker: a chartless end at `t = 1`
(the leg is no ray), or a chord chart tail (the last piece is the tail's tube piece), or a ray end (the hand-off to
the inverted chart). -/
def LegTrack.EndFacts {n : ℕ} (S : ℕ) (st : Settings) (c : IntrinsicSolvedCurveData n) (xs : Fin n → FBall)
    (lt : LegTrack n) : Prop :=
  (lt.tail = none ∧ lt.spec.shape ≠ LegShape.ray) ∨
  (∃ ch tail zr tauS cert, lt.tail = some (ch, tail, zr, tauS, cert) ∧ lt.pieces.getLast? = some tail ∧
    TailData S ch lt.spec xs tail zr tauS ∧ ch.valid S st c.form xs cert tail zr tauS = true ∧
    (tail.t₀ : ℝ) < tail.t₁ ∧ (tail.t₁ : ℝ) < 1 ∧ lt.spec.shape ≠ LegShape.ray) ∨
  (∃ ch tail zr tauS cert tailI, lt.tail = some (ch, tail, zr, tauS, cert) ∧ lt.pieces.getLast? = some tail ∧
    lt.spec.shape = LegShape.ray ∧ rayHand S xs ch.κ tail = some tailI ∧
    TailData S ch (LegSpec.rayChord (1 / tail.t₀)) xs tailI zr tauS ∧
    ch.valid S st (c.form.rayInverted lt.spec.start lt.spec.finish ch.κ) xs cert tailI zr tauS = true ∧
    krawczykDisc S (c.form.rayInverted lt.spec.start lt.spec.finish ch.κ).poly xs
      ((LegSpec.rayChord (1 / tail.t₀)).pieceBall S xs tailI.t₀ tailI.t₁) tailI.disc = true)

/-- The facts of the start head of a tracked leg at `x` (the checks of `startOK` with the tube root `y`): the head
piece is the first tube piece; the leg is no ray; the reversed chart is valid, exact, of pole order `0`; its tail
data, `krawczykDisc` over the reversed head piece and the start enclosure exist; the start place has the `.exact`
selector of that chart; the tube root at the head's start lies in the head disc. -/
def IntrinsicSolvedCurveData.HeadFacts {n : ℕ} (c : IntrinsicSolvedCurveData n) (st : Settings) (S : ℕ)
    (xs : Fin n → FBall) (x : Fin n → ℝ) (lt : LegTrack n) (y : ℝ → ℂ) : Prop :=
  ∀ ch hd zr tauS cert, lt.head = some (ch, hd, zr, tauS, cert) →
    lt.pieces.head? = some hd ∧ lt.spec.shape ≠ LegShape.ray ∧ ch.exactOrdinate = true ∧
    TailData S ch lt.spec.rev xs hd.rev zr tauS ∧ ch.valid S st c.form xs cert hd.rev zr tauS = true ∧
    (0 : ℝ) < hd.t₀ ∧ (hd.t₀ : ℝ) < hd.t₁ ∧ (hd.t₁ : ℝ) ≤ 1 ∧
    krawczykDisc S c.form.poly xs (lt.spec.rev.pieceBall S xs hd.rev.t₀ hd.rev.t₁) hd.rev.disc = true ∧
    ch.poleOrder c.form.secondDerivative = 0 ∧
    (∃ I F' F, startTailEnclosure? S st c.form xs hd zr tauS ch .phaseDerivative cert = some (I, F', F)) ∧
    (∃ y0e e k, c.placeSelector c.marking.startPlace = some (PlaceSelector.exact y0e e k) ∧ ch.y0 = y0e ∧
      ∀ x' : Fin n → ℝ, c.baseAt x' c.marking.startPlace = some (cpt x' ch.a)) ∧
    cpt x lt.spec.start = cpt x ch.a ∧ hd.disc.Contains S (y hd.t₀) ∧
    c.startSideOK S st xs lt.spec ch hd.rev tauS = true

theorem IntrinsicSolvedCurveData.trackOne_sound {n S : ℕ} (hS : 0 < S) (c : IntrinsicSolvedCurveData n)
    (st : Settings) {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j))
    {cs : List Cluster} {RC : ℕ} {lp : Option ℕ} {isLast : Bool} {prev : Option (FBall × ClosedFormComplexExpr n)}
    {l : LegSpec n} {lt : LegTrack n} {nxt : Option (FBall × ClosedFormComplexExpr n)}
    (h : c.trackOne st S xs cs RC lp isLast prev l = some (lt, nxt)) (yin : ℂ)
    (hin : ∀ d fin, prev = some (d, fin) → d.Contains S yin ∧ c.form.poly.eval x (cpt x fin) yin = 0) :
    lt.spec = l ∧
    piecesDenOk S c.form.secondDerivative xs l lt.pieces = true ∧
    (∀ pc ∈ lt.pieces, krawczykDisc S c.form.poly xs (l.pieceBall S xs pc.t₀ pc.t₁) pc.disc = true) ∧
    ∃ (y : ℝ → ℂ), TrackRes S c.form.poly x l lt.pieces lt.startT lt.endT y ∧
      lt.EndFacts S st c xs ∧
      (lt.tail = none → ∃ dEnd : FBall, nxt = some (dEnd, l.finish) ∧ dEnd.Contains S (y 1)) ∧
      (lt.tail ≠ none → nxt = none ∧ isLast = true) ∧
      (∀ d fin, prev = some (d, fin) → lt.head = none ∧ y 0 = yin) ∧
      (prev = none → lt.head = none → ∃ z₀ sel, c.baseAt x c.marking.startPlace = some z₀ ∧
        c.placeSelector c.marking.startPlace = some sel ∧ sel.IsRootAt c.form.poly x z₀ (y 0) ∧
        ∀ y₂, sel.IsRootAt c.form.poly x z₀ y₂ → y₂ = y 0) ∧
      c.HeadFacts st S xs x lt y := by
  unfold IntrinsicSolvedCurveData.trackOne at h
  obtain ⟨⟨init, hd⟩, hmem, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pieces, dEnd, htl, hspec, hpcs, hhs, hden, hcase⟩ := c.trackAfter_cases st h
  subst hspec
  subst hpcs
  have hkr := trackLeg_krawczyk_tube htl
  have hb : lt.pieces.getLast?.map TubePiece.t₁ = some lt.endT := by
    rcases hcase with ⟨htn, hend, -, -⟩ | ⟨ch, tail, zr, tauS, cert, htt, hlast, -⟩ |
      ⟨ch, tail, zr, tauS, cert, tailI, htt, hlast, -⟩
    · rw [LegTrack.endT_none htn]
      unfold piecesEndAt at hend
      cases hh : lt.pieces.getLast? with
      | none => simp [hh] at hend
      | some p => simpa [hh] using hend
    · rw [LegTrack.endT_some htt, hlast]; rfl
    · rw [LegTrack.endT_some htt, hlast]; rfl
  refine ⟨rfl, hden, hkr, ?_⟩
  -- the root, from the start candidate
  have key : ∃ (y : ℝ → ℂ), TrackRes S c.form.poly x lt.spec lt.pieces lt.startT lt.endT y ∧
      (∀ d fin, prev = some (d, fin) → lt.head = none ∧ y 0 = yin) ∧
      (prev = none → lt.head = none → ∃ z₀ sel, c.baseAt x c.marking.startPlace = some z₀ ∧
        c.placeSelector c.marking.startPlace = some sel ∧ sel.IsRootAt c.form.poly x z₀ (y 0) ∧
        ∀ y₂, sel.IsRootAt c.form.poly x z₀ y₂ → y₂ = y 0) ∧
      c.HeadFacts st S xs x lt y ∧ dEnd.Contains S (y lt.endT) := by
    -- the start check: no head, or the head data
    have hnohead : hd = none → lt.head = none ∧ piecesStartAtZero lt.pieces = true := by
      intro hh
      subst hh
      unfold IntrinsicSolvedCurveData.startOK at hhs
      by_cases hp : piecesStartAtZero lt.pieces = true
      · rw [if_pos hp] at hhs
        exact ⟨(Option.some.inj hhs).symm, hp⟩
      · rw [if_neg hp] at hhs
        exact absurd hhs (by simp)
    rcases c.trackInit_mem st hmem with ⟨d, fin, hprev, he, hinit, hhd⟩ | ⟨hprev, s, sel, hpf, he, hsel, hinit, hhd⟩ |
        ⟨hprev, W, tauS₀, ch, hhd, hch, hinit⟩
    · -- after a previous leg
      subst hprev; subst hinit
      obtain ⟨hnh, hz⟩ := hnohead hhd
      have hstart : lt.startT = 0 := LegTrack.startT_none hnh
      have ha : lt.pieces.head?.map TubePiece.t₀ = some lt.startT := by
        rw [hstart]; unfold piecesStartAtZero at hz
        cases hh : lt.pieces.head? with
        | none => simp [hh] at hz
        | some p => simpa [hh] using hz
      obtain ⟨hdd, hr⟩ := hin d fin rfl
      have hpt : (lt.spec.at x).point ((lt.startT : ℚ) : ℝ) = cpt x fin := by
        rw [hstart, Rat.cast_zero, LegSpec.point_zero]; exact (cpt_of_exprEqB he x).symm
      obtain ⟨y, hy0, hres, hend'⟩ := trackLeg_sound_inl hS hxs htl hdd ha hb (by rw [hpt]; exact hr)
      refine ⟨y, hres, fun d' fin' hp => ⟨hnh, ?_⟩, fun hp => by simp at hp,
        fun ch hd' zr tauS cert hh => by rw [hnh] at hh; simp at hh, hend'⟩
      have : y ((lt.startT : ℚ) : ℝ) = yin := hy0
      rw [hstart] at this; simpa using this
    · -- a regular start of the first leg
      subst hprev; subst hinit
      obtain ⟨hnh, hz⟩ := hnohead hhd
      have hstart : lt.startT = 0 := LegTrack.startT_none hnh
      have ha : lt.pieces.head?.map TubePiece.t₀ = some lt.startT := by
        rw [hstart]; unfold piecesStartAtZero at hz
        cases hh : lt.pieces.head? with
        | none => simp [hh] at hz
        | some p => simpa [hh] using hz
      have hpt : (lt.spec.at x).point ((lt.startT : ℚ) : ℝ) = cpt x s := by
        rw [hstart, Rat.cast_zero, LegSpec.point_zero]; exact (cpt_of_exprEqB he x).symm
      obtain ⟨y₀, ⟨hroot, huq⟩, y, hy0, hres, hend'⟩ :=
        trackLeg_sound_inr hS hxs htl ha hb (by rw [hpt]; exact (cpt_of_exprEqB he x))
      rw [hpt] at hroot huq
      have hbase : c.baseAt x c.marking.startPlace = some (cpt x s) := by
        unfold IntrinsicSolvedCurveData.baseAt
        rw [placeAt_eq, hpf]; rfl
      have hy0' : y 0 = y₀ := by
        have : y ((lt.startT : ℚ) : ℝ) = y₀ := hy0
        rw [hstart] at this; simpa using this
      refine ⟨y, hres, fun d fin hp => by simp at hp, fun _ _ => ⟨cpt x s, sel, hbase, hsel, ?_, ?_⟩,
        fun ch hd' zr tauS cert hh => by rw [hnh] at hh; simp at hh, hend'⟩
      · rw [hy0']; exact hroot
      · intro y₂ h2; rw [hy0']; exact huq y₂ h2
    · -- an integrable start of the first leg
      subst hprev; subst hinit; subst hhd
      unfold IntrinsicSolvedCurveData.startOK at hhs
      rw [hch] at hhs
      dsimp only [Option.bind] at hhs
      obtain ⟨hp, hhp, hhs⟩ := Option.bind_eq_some_iff.1 hhs
      obtain ⟨tauS, htau, hhs⟩ := Option.bind_eq_some_iff.1 hhs
      split_ifs at hhs with hc
      have hheadeq : lt.head = some (ch, hp, lt.spec.rev.pieceBall S xs (1 - hp.t₀) 1, tauS,
          c.form.principalCerts c.marking.startPlace) := (Option.some.inj hhs).symm
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have h1' := fballEq_eq h1
      rcases hw : ch.wDisc? S st c.form xs hp.rev tauS with _ | W'
      · rw [hw] at h2; exact absurd h2 (by simp)
      rw [hw] at h2
      have hWeq := fballEq_eq h2
      subst hWeq
      subst h1'
      unfold IntrinsicSolvedCurveData.headOK at h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨⟨⟨⟨⟨⟨⟨h0p, h01p, h1p⟩, hvalid⟩, hq⟩, hex⟩, hkrh⟩, hIs⟩, hside⟩ := h3
      have hstart : lt.startT = hp.t₀ := LegTrack.startT_some hheadeq
      have htd : TailData S ch lt.spec.rev xs hp.rev (lt.spec.rev.pieceBall S xs (1 - hp.t₀) 1) tauS := ⟨rfl, htau⟩
      obtain ⟨hZ, hY, hshape, hfin, he1, -⟩ := EndChart.tauStar?_sound hS hxs htau
      obtain ⟨y₀, hyH, hroot⟩ := handoff_root hS c.form st xs (c.form.principalCerts c.marking.startPlace) hxs
        lt.spec hp _ tauS ch htd hvalid hw
      have ha : lt.pieces.head?.map TubePiece.t₀ = some lt.startT := by rw [hstart, hhp]; rfl
      obtain ⟨y, hy0, hres, hend⟩ := trackLeg_sound_inl hS hxs htl hyH ha hb (by rw [hstart]; exact hroot)
      have hmem : hp ∈ lt.pieces := List.mem_of_mem_head? hhp
      have hdisc0 : hp.disc.Contains S (y hp.t₀) :=
        (hres.2.2.1 hp hmem hp.t₀ ⟨le_rfl, by exact_mod_cast h01p.le⟩).1
      obtain ⟨I, F', F, hIe⟩ : ∃ I F' F, startTailEnclosure? S st c.form xs hp
          (lt.spec.rev.pieceBall S xs (1 - hp.t₀) 1) tauS ch .phaseDerivative
            (c.form.principalCerts c.marking.startPlace) = some (I, F', F) := by
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hIs
        exact ⟨r.1, r.2.1, r.2.2, hr⟩
      refine ⟨y, hres, fun d fin hp' => by simp at hp', fun hp' hnh => by rw [hheadeq] at hnh; simp at hnh,
        fun ch' hd' zr' tauS' cert' hh => ?_, hend⟩
      rw [hheadeq] at hh
      simp only [Option.some.injEq, Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hh
      exact ⟨hhp, hshape, hex, htd, hvalid, by exact_mod_cast h0p, by exact_mod_cast h01p,
        by exact_mod_cast h1p, hkrh, hq, ⟨I, F', F, hIe⟩, endChart_exact c lt.spec c.marking.startPlace hch hex hZ,
        hfin, hdisc0, hside⟩
  obtain ⟨y, hres, hyin, hnone, hhead, hend⟩ := key
  refine ⟨y, hres, ?_, ?_, ?_, hyin, hnone, hhead⟩
  · rcases hcase with ⟨htn, -, hsh, -⟩ | ⟨ch, tail, zr, tauS, cert, htt, hlast, -, htd, hv, h1, h2, hsh, -⟩ |
      ⟨ch, tail, zr, tauS, cert, tailI, htt, hlast, -, hr, -, hhand, htd, hv, hk⟩
    · exact Or.inl ⟨htn, hsh⟩
    · exact Or.inr (Or.inl ⟨ch, tail, zr, tauS, cert, htt, hlast, htd, hv, h1, h2, hsh⟩)
    · exact Or.inr (Or.inr ⟨ch, tail, zr, tauS, cert, tailI, htt, hlast, hr, hhand, htd, hv, hk⟩)
  · intro htn
    rcases hcase with ⟨-, -, -, hnx⟩ | ⟨ch, tail, zr, tauS, cert, htt, -⟩ | ⟨ch, tail, zr, tauS, cert, tailI, htt, -⟩
    · refine ⟨dEnd, hnx, ?_⟩
      have e1 : ((lt.endT : ℚ) : ℝ) = 1 := by rw [LegTrack.endT_none htn]; simp
      rw [e1] at hend
      exact hend
    · rw [htn] at htt; exact absurd htt (by simp)
    · rw [htn] at htt; exact absurd htt (by simp)
  · intro htn
    rcases hcase with ⟨htn', -⟩ | ⟨ch, tail, zr, tauS, cert, htt, hlast, hnx, htd, hv, h1, h2, hsh, hl⟩ |
      ⟨ch, tail, zr, tauS, cert, tailI, htt, hlast, hnx, hr, hl, -⟩
    · exact absurd htn' htn
    · exact ⟨hnx, hl⟩
    · exact ⟨hnx, hl⟩

/-- What the realisation needs of one tracked leg `lt` with lift `p`: the tube part on `[startT, endT]` (`startT = 0`,
or the start `t₀ > 0` of the head piece; `endT = 1`, or the chart cut `t₁`, or the hand-off `T₁` of a ray), the
continuity of `F'` and `F` on `[0, endT]` (at a head start they are honest limits), and, for a leg without a head,
the simple root at the start. The chart tail and the head are `TailOk`. -/
structure LegLiftOk {n : ℕ} (S : ℕ) (f : CurveForm n) (x : Fin n → ℝ) (lt : LegTrack n)
    (p : Leg × SheetLift) : Prop where
  leg : p.1 = lt.spec.at x
  adm : f.LiftAdmissible x p.1 p.2
  facts : ∀ pc ∈ lt.pieces, PieceFacts S f.poly f.secondDerivative x lt.spec pc p.2.y p.2.value p.2.phase
  chain : ChainFrom lt.startT lt.pieces ∧ chainEnd lt.startT lt.pieces = lt.endT
  startT_lt : lt.startT < lt.endT
  endT_pos : (0 : ℚ) < lt.endT
  contV : ContinuousOn p.2.value (Set.Icc 0 (lt.endT : ℝ))
  contP : ContinuousOn p.2.phase (Set.Icc 0 (lt.endT : ℝ))
  shape : lt.tail = none → lt.spec.shape ≠ LegShape.ray
  simple0 : lt.head = none → ∀ y₀, Filter.Tendsto p.2.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) →
    (f.poly.pder .y).eval x (p.1.point 0) y₀ ≠ 0
  cover : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), ∃ pc ∈ lt.pieces, t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁

/-- The ends of a tracked leg: the data `tailBall?_sound_win` / `tailBallRay?_sound_win` read at the chart tail of the
last leg (a chartless leg: nothing; a chord end: the chord chart data, the window of the lift and the continuity of
`F'`, `F` on `[0, 1)`, and, for a leg without a head, the anchored form `liftOf` with `TailCtx` that the parameter
derivative reads; a ray end: the hand-off to the inverted chart; a ray carries no head), and the data
`headConsts?_sound` reads at the head (the reversed chart data, the head piece, the disc of the lift over it). -/
def TailOk {n : ℕ} (S : ℕ) (f : CurveForm n) (x : Fin n → ℝ) (xs : Fin n → FBall) (lt : LegTrack n)
    (p : Leg × SheetLift) : Prop :=
  (∀ ch tail zr tauS cert, lt.tail = some (ch, tail, zr, tauS, cert) →
    (lt.spec.shape ≠ LegShape.ray →
      TailData S ch lt.spec xs tail zr tauS ∧
      krawczykDisc S f.poly xs (lt.spec.pieceBall S xs tail.t₀ tail.t₁) tail.disc = true ∧
      TailWin S f x lt.spec tail p.2 ∧
      ContinuousOn p.2.value (Set.Ico 0 1) ∧ ContinuousOn p.2.phase (Set.Ico 0 1) ∧
      (lt.head = none → ∃ yg : ℝ → ℂ, p.2 = liftOf f x (lt.spec.at x) yg (p.2.value 0) (p.2.phase 0) ∧
        TailCtx S f x lt.spec tail yg)) ∧
    (lt.spec.shape = LegShape.ray →
      ∃ tailI, rayHand S xs ch.κ tail = some tailI ∧
        TailData S ch (LegSpec.rayChord (1 / tail.t₀)) xs tailI zr tauS ∧
        krawczykDisc S (f.rayInverted lt.spec.start lt.spec.finish ch.κ).poly xs
          ((LegSpec.rayChord (1 / tail.t₀)).pieceBall S xs tailI.t₀ tailI.t₁) tailI.disc = true ∧
        ∃ yg : ℝ → ℂ, p.2 = liftOf f x (lt.spec.at x) yg (p.2.value 0) (p.2.phase 0) ∧
          RayCtx S f x lt.spec tail yg)) ∧
  (∀ ch hd zr tauS cert, lt.head = some (ch, hd, zr, tauS, cert) →
    TailData S ch lt.spec.rev xs hd.rev zr tauS ∧
    (0 : ℝ) < hd.t₀ ∧ (hd.t₀ : ℝ) < hd.t₁ ∧ (hd.t₁ : ℝ) ≤ 1 ∧
    krawczykDisc S f.poly xs (lt.spec.rev.pieceBall S xs hd.rev.t₀ hd.rev.t₁) hd.rev.disc = true ∧
    ch.poleOrder f.secondDerivative = 0 ∧
    (∀ t ∈ Set.Ioo (hd.t₀ : ℝ) hd.t₁, hd.disc.Contains S (p.2.y t)))

/-- THE lift lemma: the `LegLiftOk` facts of an abstract lift `s` of a tracked leg (one lemma for every start, head
or not, and every end, chartless, chord or ray): `s` is admissible on the leg, agrees with the tracked root on the
tube part `[startT, endT]`, `F'` and `F` are continuous on `[0, endT]`, and a leg without a head starts at a simple
root. -/
theorem legLiftOk_mk {n S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} (lt : LegTrack n) {s : SheetLift}
    {y : ℝ → ℂ} (hres : TrackRes S f.poly x lt.spec lt.pieces lt.startT lt.endT y)
    (hsy : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), s.y t = y t)
    (h0 : (0 : ℚ) ≤ lt.startT) (hlt : lt.startT < lt.endT)
    (hint : ∀ t ∈ Set.Ioo (lt.startT : ℝ) (lt.endT : ℝ), t ∈ (lt.spec.at x).interior)
    (hadm : f.LiftAdmissible x (lt.spec.at x) s)
    (hVc : ContinuousOn s.value (Set.Icc 0 (lt.endT : ℝ)))
    (hPc : ContinuousOn s.phase (Set.Icc 0 (lt.endT : ℝ)))
    (hshape : lt.tail = none → lt.spec.shape ≠ LegShape.ray)
    (hsimple : lt.head = none → ∀ y₀, Filter.Tendsto s.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) →
      (f.poly.pder .y).eval x ((lt.spec.at x).point 0) y₀ ≠ 0) :
    LegLiftOk S f x lt (lt.spec.at x, s) := by
  obtain ⟨hc, hsheet, hdisc, hord, hcov, hhdr, hlastR, hch⟩ := hres
  have hne : lt.pieces ≠ [] := by
    intro he
    obtain ⟨pc, hpc, -⟩ := hcov lt.startT ⟨le_rfl, by exact_mod_cast hlt.le⟩
    simp [he] at hpc
  obtain ⟨q, hq⟩ : ∃ q, lt.pieces.getLast? = some q := by
    cases hh : lt.pieces.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hh) hne
    | some q => exact ⟨q, rfl⟩
  have hs0 : (0 : ℝ) ≤ lt.startT := by exact_mod_cast h0
  refine ⟨rfl, hadm, fun pc hpc => ?_, ⟨chainFrom_of_piecesChain lt.pieces lt.startT hch hhdr
    (fun pc hpc => (hord pc hpc).2.1), ?_⟩, hlt, lt_of_le_of_lt h0 hlt, hVc, hPc, hshape, hsimple,
    fun t ht => hcov t ht⟩
  · have hb := hord pc hpc
    have hp0 : (lt.startT : ℝ) ≤ pc.t₀ := by exact_mod_cast hb.1
    have hp1 : (pc.t₁ : ℝ) ≤ lt.endT := by exact_mod_cast hb.2.2
    have hsub : Set.Icc (pc.t₀ : ℝ) pc.t₁ ⊆ Set.Icc 0 (lt.endT : ℝ) := fun t ht =>
      ⟨le_trans hs0 (le_trans hp0 ht.1), le_trans ht.2 hp1⟩
    refine PieceFacts.of_lift_ioo hadm (fun t ht => hint t ⟨lt_of_le_of_lt hp0 ht.1, lt_of_lt_of_le ht.2 hp1⟩)
      (fun t ht y' hy' hr => ?_) (hVc.mono hsub) (hPc.mono hsub)
    rw [(hdisc pc hpc t ht).2 y' hy' hr]
    exact (hsy t ⟨le_trans hp0 ht.1, le_trans ht.2 hp1⟩).symm
  · rw [chainEnd_of_getLast lt.pieces lt.startT q hq]
    exact hlastR q hq

/-- The lift of a tracked leg, ONE lemma for every start (a regular start, or an integrable branch end: the head) and
every end (chartless, chord chart, ray chart). Without a head the lift is `liftOf` of the glued root, anchored at `0`;
with a head it is `liftHead`, anchored at the head's start `t₀ = startT` (the root is glued on `(0, t₁]` by the
reversed chart; `F'`, `F` are honest limits at `0`). Output: the glued root, the lift, the start limit root, and the
packages `LegLiftOk`, `TailOk` with the start values and the end limits. -/
theorem legLift_exists {n S : ℕ} (hS : 0 < S) (c : IntrinsicSolvedCurveData n) (st : Settings)
    (b : CertifiedParameters n) {x : Fin n → ℝ} (hx : b.Mem x) (lt : LegTrack n) {y : ℝ → ℂ}
    (hres : TrackRes S c.form.poly x lt.spec lt.pieces lt.startT lt.endT y)
    (hden : piecesDenOk S c.form.secondDerivative (b.toBalls S) lt.spec lt.pieces = true)
    (hkr : ∀ pc ∈ lt.pieces, krawczykDisc S c.form.poly (b.toBalls S)
      (lt.spec.pieceBall S (b.toBalls S) pc.t₀ pc.t₁) pc.disc = true)
    (hend : lt.EndFacts S st c (b.toBalls S)) (hhead : c.HeadFacts st S (b.toBalls S) x lt y) (a0 b0 : ℂ) :
    ∃ (yg : ℝ → ℂ) (s : SheetLift) (y' : ℂ), s.y = yg ∧
      (∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), yg t = y t) ∧
      LegLiftOk S c.form x lt (lt.spec.at x, s) ∧ TailOk S c.form x (b.toBalls S) lt (lt.spec.at x, s) ∧
      s.value 0 = a0 ∧ s.phase 0 = b0 ∧ s.StartLim y' a0 b0 ∧
      (lt.head = none → y' = y 0) ∧
      (∀ ch hd zr tauS cert, lt.head = some (ch, hd, zr, tauS, cert) →
        y' = cpt x ch.y0 ∧ c.form.poly.eval x ((lt.spec.at x).point 0) y' = 0) ∧
      (lt.head = none → s = liftOf c.form x (lt.spec.at x) yg a0 b0) ∧
      (∀ ch hd zr tauS cert, lt.head = some (ch, hd, zr, tauS, cert) →
        ∃ v₀, s = liftHead c.form x (lt.spec.at x) yg hd.t₀ v₀ a0 b0) ∧
      (lt.tail = none → Filter.Tendsto s.y (nhdsWithin 1 (Set.Iio 1)) (nhds (y 1)) ∧
        Filter.Tendsto s.value (nhdsWithin 1 (Set.Iio 1)) (nhds (s.value 1)) ∧
        Filter.Tendsto s.phase (nhdsWithin 1 (Set.Iio 1)) (nhds (s.phase 1))) := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  have hres0 := hres
  obtain ⟨hc, hsheet, hdisc, hord, hcov, hhdr, hlastR, hch⟩ := hres
  have hdenAll : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ),
      c.form.secondDerivative.den.eval x ((lt.spec.at x).point t) (y t) ≠ 0 := by
    intro t ht
    obtain ⟨pc, hpc, hpt⟩ := hcov t ht
    exact piecesDenOk_sound hS hxs hden (fun pc hpc t ht => (hdisc pc hpc t ht).1) pc hpc t hpt
  -- the start and the end numbers
  have h0 : (0 : ℚ) ≤ lt.startT := by
    rcases lt.head_cases with hh | ⟨ch, hd, zr, tauS, cert, hh⟩
    · rw [LegTrack.startT_none hh]
    · obtain ⟨-, -, -, -, -, h0p, -⟩ := hhead ch hd zr tauS cert hh
      rw [LegTrack.startT_some hh]; exact_mod_cast h0p.le
  have hlt : lt.startT < lt.endT := by
    rcases hend with ⟨htn, -⟩ | ⟨ch, tail, zr, tauS, cert, htt, hlast, -, -, ht01, -⟩ |
      ⟨ch, tail, zr, tauS, cert, tailI, htt, hlast, -, hhand, -⟩
    · rw [LegTrack.endT_none htn]
      rcases lt.head_cases with hh | ⟨ch, hd, zr, tauS, cert, hh⟩
      · rw [LegTrack.startT_none hh]; norm_num
      · obtain ⟨-, -, -, -, -, -, h01p, h1p, -⟩ := hhead ch hd zr tauS cert hh
        rw [LegTrack.startT_some hh]
        exact_mod_cast lt_of_lt_of_le h01p h1p
    · rw [LegTrack.endT_some htt]
      have := (hord tail (List.mem_of_getLast? hlast)).1
      exact lt_of_le_of_lt this (by exact_mod_cast ht01)
    · rw [LegTrack.endT_some htt]
      obtain ⟨-, h01q, -, -⟩ := rayHand_spec hhand
      have := (hord tail (List.mem_of_getLast? hlast)).1
      exact lt_of_le_of_lt this h01q
  have hE1 : lt.spec.shape ≠ LegShape.ray → (lt.endT : ℝ) ≤ 1 := by
    intro hsh
    rcases hend with ⟨htn, -⟩ | ⟨ch, tail, zr, tauS, cert, htt, -, -, -, -, ht1, -⟩ |
      ⟨ch, tail, zr, tauS, cert, tailI, htt, hlast, hray, -⟩
    · rw [LegTrack.endT_none htn]; simp
    · rw [LegTrack.endT_some htt]; exact ht1.le
    · exact absurd hray hsh
  have hint : ∀ t ∈ Set.Ioo (lt.startT : ℝ) (lt.endT : ℝ), t ∈ (lt.spec.at x).interior := by
    intro t ht
    have h0r : (0 : ℝ) ≤ lt.startT := by exact_mod_cast h0
    by_cases hsh : lt.spec.shape = LegShape.ray
    · have hray : (lt.spec.at x).shape = LegShape.ray := hsh
      simp only [Leg.interior, hray]
      exact lt_of_le_of_lt h0r ht.1
    · rw [Leg.interior_of_ne_ray (l := lt.spec.at x) hsh]
      exact ⟨lt_of_le_of_lt h0r ht.1, lt_of_lt_of_le ht.2 (hE1 hsh)⟩
  have hshape : lt.tail = none → lt.spec.shape ≠ LegShape.ray := by
    rcases hend with ⟨-, hsh⟩ | ⟨ch, tail, zr, tauS, cert, htt, -⟩ | ⟨ch, tail, zr, tauS, cert, tailI, htt, -⟩
    · exact fun _ => hsh
    · exact fun h => by rw [htt] at h; cases h
    · exact fun h => by rw [htt] at h; cases h
  -- the head clause of `TailOk`, for every lift that agrees with the tube root
  have hHC : ∀ s : SheetLift, (∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), s.y t = y t) →
      ∀ ch hd zr tauS cert, lt.head = some (ch, hd, zr, tauS, cert) →
        TailData S ch lt.spec.rev (b.toBalls S) hd.rev zr tauS ∧
        (0 : ℝ) < hd.t₀ ∧ (hd.t₀ : ℝ) < hd.t₁ ∧ (hd.t₁ : ℝ) ≤ 1 ∧
        krawczykDisc S c.form.poly (b.toBalls S) (lt.spec.rev.pieceBall S (b.toBalls S) hd.rev.t₀ hd.rev.t₁)
          hd.rev.disc = true ∧ ch.poleOrder c.form.secondDerivative = 0 ∧
        (∀ t ∈ Set.Ioo (hd.t₀ : ℝ) hd.t₁, hd.disc.Contains S (s.y t)) := by
    intro s hs ch hd zr tauS cert hh
    obtain ⟨hhp, -, -, htd, -, h0p, h01p, h1p, hkrh, hq, -⟩ := hhead ch hd zr tauS cert hh
    have hmem : hd ∈ lt.pieces := List.mem_of_mem_head? hhp
    have hb := hord hd hmem
    have hts : (lt.startT : ℝ) = hd.t₀ := by rw [LegTrack.startT_some hh]
    refine ⟨htd, h0p, h01p, h1p, hkrh, hq, fun t ht => ?_⟩
    rw [hs t ⟨by rw [hts]; exact ht.1.le, le_trans ht.2.le (by exact_mod_cast hb.2.2)⟩]
    exact (hdisc hd hmem t ⟨ht.1.le, ht.2.le⟩).1
  rcases lt.head_cases with hh | ⟨ch, hd, zr, tauS, cert, hh⟩
  · -- a regular start: the lift is `liftOf` of the glued root, anchored at `0`
    have hstart : lt.startT = 0 := LegTrack.startT_none hh
    have hs' : (lt.startT : ℝ) = 0 := by rw [hstart]; simp
    have hnohd : ∀ ch hd zr tauS cert, lt.head = some (ch, hd, zr, tauS, cert) → False := by
      intro ch hd zr tauS cert h'; rw [hh] at h'; cases h'
    rcases hend with ⟨htn, hsh⟩ | ⟨ch, tail, zr, tauS, cert, htt, hlast, htd, hv, ht01, ht1, hsh⟩ |
      ⟨ch, tail, zr, tauS, cert, tailI, htt, hlast, hray, hhand, htd, hv, hk⟩
    · -- a chartless end
      have hE : lt.endT = 1 := LegTrack.endT_none htn
      have he' : (lt.endT : ℝ) = 1 := by rw [hE]; simp
      rw [hs', he'] at hc hsheet hcov hdenAll
      have hIco : Set.Ico (0 : ℝ) 1 ⊆ Set.Icc 0 1 := Set.Ico_subset_Icc_self
      have hsep : ∀ t ∈ Set.Icc (0 : ℝ) 1, cpolyAt c.form.poly.lead x ((lt.spec.at x).point t) ≠ 0 ∧
          (c.form.poly.polyAt x ((lt.spec.at x).point t)).Separable :=
        fun t ht => (c.form.poly.mem_base_iff x _).1 (hsheet t ht).1
      have hroot : ∀ t ∈ Set.Icc (0 : ℝ) 1, c.form.poly.eval x ((lt.spec.at x).point t) (y t) = 0 :=
        fun t ht => (hsheet t ht).2
      have hPy : ∀ t ∈ Set.Icc (0 : ℝ) 1, (c.form.poly.pder .y).eval x ((lt.spec.at x).point t) (y t) ≠ 0 :=
        fun t ht => c.form.poly.pder_ne_zero_of_sheet x (hsep t ht).2 (hroot t ht)
      have hadm := liftOf_admissible c.form x (lt.spec.at x) hsh (hc.mono hIco) (fun t ht => (hsep t (hIco ht)).1)
        (fun t ht => hPy t (hIco ht)) (fun t ht => hroot t (hIco ht)) (fun t ht => hdenAll t (hIco ht)) a0 b0
      obtain ⟨hvc, hphc⟩ := liftOf_continuousOn_Icc c.form x (lt.spec.at x) hc hdenAll a0 b0
      have hsl := liftOf_startLim c.form x (lt.spec.at x) hsh (hc.mono hIco) (fun t ht => hdenAll t (hIco ht)) a0 b0
      have hel := liftOf_endLim c.form x (lt.spec.at x) hc hdenAll a0 b0
      have hsyy : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), (liftOf c.form x (lt.spec.at x) y a0 b0).y t = y t :=
        fun t ht => rfl
      refine ⟨y, liftOf c.form x (lt.spec.at x) y a0 b0, y 0, rfl, fun t ht => rfl, ?_, ⟨?_, hHC _ hsyy⟩,
        prim0_zero _ _, prim0_zero _ _, hsl, fun _ => rfl, fun ch hd zr tauS cert h' => (hnohd ch hd zr tauS cert h').elim,
        fun _ => rfl, fun ch hd zr tauS cert h' => (hnohd ch hd zr tauS cert h').elim, fun _ => hel⟩
      · refine legLiftOk_mk lt hres0 hsyy h0 hlt hint hadm (by rw [he']; exact hvc) (by rw [he']; exact hphc) hshape ?_
        intro _ y₀ hy₀
        rw [tendsto_nhds_unique hy₀ hsl.1]
        exact hPy 0 ⟨le_rfl, zero_le_one⟩
      · intro ch' tail' zr' tauS' cert' h'; rw [htn] at h'; cases h'
    · -- a chord chart end
      have hE : lt.endT = tail.t₁ := LegTrack.endT_some htt
      have hte : (lt.endT : ℝ) = tail.t₁ := by rw [hE]
      rw [hs', hte] at hc hsheet hcov hdenAll
      have htmem : tail ∈ lt.pieces := List.mem_of_getLast? hlast
      have hb0 := hord tail htmem
      have h00 : (0 : ℝ) ≤ tail.t₀ := by
        have := hb0.1; rw [hstart] at this; exact_mod_cast this
      have h0t : (0 : ℝ) ≤ tail.t₁ := h00.trans ht01.le
      have hdisc_te : tail.disc.Contains S (y tail.t₁) := (hdisc tail htmem tail.t₁ ⟨ht01.le, le_rfl⟩).1
      obtain ⟨yg, hyg, hycont, hroot, hPy, hlead, hden'⟩ := glued_root c.form hS st b cert hx lt.spec tail zr tauS ch htd hv
        h0t ht01 ht1 (hkr tail htmem) hc hsheet hdisc_te hdenAll
      have hctx : TailCtx S c.form x lt.spec tail yg :=
        ⟨h00, ht01, ht1, hycont, hden', hroot, hPy, fun t ht => by
          rw [hyg t ⟨le_trans h00 ht.1.le, ht.2.le⟩]
          exact (hdisc tail htmem t ⟨ht.1.le, ht.2.le⟩).1⟩
      have hspan : (lt.spec.at x).span = Set.Ico 0 1 := Leg.span_of_ne_ray hsh
      have hadm := liftOf_admissible_span c.form x (lt.spec.at x) (by rw [hspan]; exact hycont)
        (by rw [hspan]; exact hlead) (by rw [hspan]; exact hPy) (by rw [hspan]; exact hroot)
        (by rw [hspan]; exact hden') a0 b0
      obtain ⟨hvC, hphC⟩ := lift_continuous_span c.form x (lt.spec.at x) a0 b0 (by rw [hspan]; exact hycont)
        (by rw [hspan]; exact hden')
      have hsl := liftOf_startLim_span c.form x (lt.spec.at x) (by rw [hspan]; exact hycont)
        (by rw [hspan]; exact hden') a0 b0
      rw [hspan] at hvC hphC
      have hsub : Set.Icc (0 : ℝ) tail.t₁ ⊆ Set.Ico 0 1 := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht1⟩
      have hyg' : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), yg t = y t :=
        fun t ht => hyg t (by rw [hs', hte] at ht; exact ht)
      have hsyy : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), (liftOf c.form x (lt.spec.at x) yg a0 b0).y t = y t :=
        hyg'
      refine ⟨yg, liftOf c.form x (lt.spec.at x) yg a0 b0, yg 0, rfl, hyg', ?_, ⟨?_, hHC _ hsyy⟩, prim0_zero _ _,
        prim0_zero _ _, hsl, fun _ => hyg 0 ⟨le_rfl, h0t⟩,
        fun ch hd zr tauS cert h' => (hnohd ch hd zr tauS cert h').elim, fun _ => rfl,
        fun ch hd zr tauS cert h' => (hnohd ch hd zr tauS cert h').elim,
        fun h => by rw [htt] at h; cases h⟩
      · refine legLiftOk_mk lt hres0 hsyy h0 hlt hint hadm (by rw [hte]; exact hvC.mono hsub)
          (by rw [hte]; exact hphC.mono hsub) hshape ?_
        intro _ y₀ hy₀
        rw [tendsto_nhds_unique hy₀ hsl.1]
        exact hPy 0 ⟨le_rfl, zero_lt_one⟩
      · intro ch' tail' zr' tauS' cert' h'
        rw [htt] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
        exact ⟨fun _ => ⟨htd, hkr tail htmem, hctx.win a0 b0, hvC, hphC,
          fun _ => ⟨yg, by simp [liftOf, prim0_zero], hctx⟩⟩, fun hr => absurd hr hsh⟩
    · -- a ray end
      have hE : lt.endT = tail.t₁ := LegTrack.endT_some htt
      have hte : (lt.endT : ℝ) = tail.t₁ := by rw [hE]
      rw [hs', hte] at hc hsheet hcov hdenAll
      obtain ⟨h0q, h01q, hI0, hI1⟩ := rayHand_spec hhand
      have htmem : tail ∈ lt.pieces := List.mem_of_getLast? hlast
      have hdisc_te : tail.disc.Contains S (y tail.t₁) :=
        (hdisc tail htmem tail.t₁ ⟨le_of_lt (by exact_mod_cast h01q), le_rfl⟩).1
      obtain ⟨yg, hyg, hycont, hroot, hPy, hlead, hden'⟩ := glued_root_ray c.form hS st b cert hx lt.spec hray tail tailI
        zr tauS ch hhand htd hv hk hc hsheet hdisc_te hdenAll
      have hray' : (lt.spec.at x).shape = LegShape.ray := hray
      have hspan : (lt.spec.at x).span = Set.Ici 0 := Leg.span_of_ray hray'
      have hadm := liftOf_admissible_span c.form x (lt.spec.at x) (by rw [hspan]; exact hycont)
        (by rw [hspan]; exact hlead) (by rw [hspan]; exact hPy) (by rw [hspan]; exact hroot)
        (by rw [hspan]; exact hden') a0 b0
      obtain ⟨hvC, hphC⟩ := lift_continuous_span c.form x (lt.spec.at x) a0 b0 (by rw [hspan]; exact hycont)
        (by rw [hspan]; exact hden')
      have hsl := liftOf_startLim_span c.form x (lt.spec.at x) (by rw [hspan]; exact hycont)
        (by rw [hspan]; exact hden') a0 b0
      rw [hspan] at hvC hphC
      have hsub : Set.Icc (0 : ℝ) tail.t₁ ⊆ Set.Ici 0 := fun t ht => ht.1
      have hyg' : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), yg t = y t :=
        fun t ht => hyg t (by rw [hs', hte] at ht; exact ht)
      have hsyy : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), (liftOf c.form x (lt.spec.at x) yg a0 b0).y t = y t :=
        hyg'
      have h0t : (0 : ℝ) ≤ tail.t₁ := by exact_mod_cast (lt_trans h0q h01q).le
      refine ⟨yg, liftOf c.form x (lt.spec.at x) yg a0 b0, yg 0, rfl, hyg', ?_, ⟨?_, hHC _ hsyy⟩, prim0_zero _ _,
        prim0_zero _ _, hsl, fun _ => hyg 0 ⟨le_rfl, h0t⟩,
        fun ch hd zr tauS cert h' => (hnohd ch hd zr tauS cert h').elim, fun _ => rfl,
        fun ch hd zr tauS cert h' => (hnohd ch hd zr tauS cert h').elim,
        fun h => by rw [htt] at h; cases h⟩
      · refine legLiftOk_mk lt hres0 hsyy h0 hlt hint hadm (by rw [hte]; exact hvC.mono hsub)
          (by rw [hte]; exact hphC.mono hsub) hshape ?_
        intro _ y₀ hy₀
        rw [tendsto_nhds_unique hy₀ hsl.1]
        exact hPy 0 le_rfl
      · intro ch' tail' zr' tauS' cert' h'
        rw [htt] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
        refine ⟨fun hne => absurd hray hne, fun _ => ⟨tailI, hhand, htd, hk, yg, by simp [liftOf, prim0_zero], ?_⟩⟩
        refine ⟨hray, by exact_mod_cast h0q, by exact_mod_cast h01q, hycont, hden', hroot, hPy, fun t ht => ?_⟩
        rw [hyg t ⟨ht.1.le |>.trans' (by exact_mod_cast h0q.le), ht.2.le⟩]
        exact (hdisc tail htmem t ⟨ht.1.le, ht.2.le⟩).1
  · -- an integrable start: the lift is `liftHead`, anchored at the head's start `t₀ = startT`
    obtain ⟨hhp, hsh, hex, htd, hv, h0p, h01p, h1p, hkrh, hq, ⟨I, F', F, hI⟩, -, -, hdisc0, -⟩ :=
      hhead ch hd zr tauS cert hh
    have hstart : lt.startT = hd.t₀ := LegTrack.startT_some hh
    have hs' : (lt.startT : ℝ) = hd.t₀ := by rw [hstart]
    have hmem : hd ∈ lt.pieces := List.mem_of_mem_head? hhp
    have hb0 := hord hd hmem
    have ht0 : (hd.t₀ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0p, lt_of_lt_of_le h01p h1p⟩
    have hdisc2 : ∀ t ∈ Set.Ioo (hd.t₀ : ℝ) hd.t₁, hd.disc.Contains S (y t) := fun t ht =>
      (hdisc hd hmem t ⟨ht.1.le, ht.2.le⟩).1
    have hshA : (lt.spec.at x).shape ≠ LegShape.ray := hsh
    have hv0 : ∀ L : ℂ, (a0 + L) - L = a0 := fun L => by ring
    have hnoanch : lt.head = none → False := fun h' => by rw [hh] at h'; cases h'
    -- the finite limit of the start integral, from the glued root
    have hLim : ∀ (yg : ℝ → ℂ), (∀ t ∈ Set.Icc (hd.t₀ : ℝ) (lt.endT : ℝ), yg t = y t) →
        ContinuousOn yg (Set.Ioo 0 1) →
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, c.form.poly.eval x ((lt.spec.at x).point t) (yg t) = 0) →
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, (c.form.poly.pder .y).eval x ((lt.spec.at x).point t) (yg t) ≠ 0) →
        ∃ L : ℂ, Filter.Tendsto (fun ε : ℝ => ∫ u in ε..(hd.t₀ : ℝ), legG c.form x (lt.spec.at x) yg u)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      intro yg hyg hcy hrt hPt
      have hh1T : (hd.t₁ : ℝ) ≤ lt.endT := by exact_mod_cast hb0.2.2
      have hsc : ContinuousOn yg (Set.Ioo 0 (hd.t₁ : ℝ)) := hcy.mono fun t ht => ⟨ht.1, ht.2.trans_le h1p⟩
      have hdisc3 : ∀ t ∈ Set.Ioo (hd.t₀ : ℝ) hd.t₁, hd.disc.Contains S (yg t) := fun t ht => by
        rw [hyg t ⟨ht.1.le, ht.2.le.trans hh1T⟩]; exact hdisc2 t ht
      obtain ⟨L, hL, -⟩ := start_integral_limit c.form hS st b cert hx lt.spec hd zr tauS ch htd hI h01p h0p hkrh hq
        ⟨yg, fun _ => 0, fun _ => 0⟩ hsc
        (fun t ht => ⟨hrt t ⟨ht.1, ht.2.trans_le h1p⟩, hPt t ⟨ht.1, ht.2.trans_le h1p⟩⟩) hdisc3
      exact ⟨L, hL⟩
    rcases hend with ⟨htn, -⟩ | ⟨ch2, tail, zr2, tauS2, cert2, htt, hlast, htd2, hv2, ht01, ht1, -⟩ |
      ⟨ch2, tail, zr2, tauS2, cert2, tailI, htt, hlast, hray, -⟩
    · -- a chartless end
      have hE : lt.endT = 1 := LegTrack.endT_none htn
      have he' : (lt.endT : ℝ) = 1 := by rw [hE]; simp
      rw [hs', he'] at hc hsheet hcov hdenAll
      obtain ⟨yg, hyg, hcy, hrt, hPt, hlt', hdt, y', hlim, hy'⟩ := head_glue_root c.form hS st b cert hx lt.spec hd zr
        tauS ch 1 htd hv h01p h0p h1p le_rfl
        hkrh hc hsheet hdisc0 hdisc2 hdenAll
      have hsub1 : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 1 := Set.Ioo_subset_Ioc_self
      obtain ⟨L, hL⟩ := hLim yg (by rw [he']; exact hyg) (hcy.mono hsub1) (fun t ht => hrt t (hsub1 ht))
        (fun t ht => hPt t (hsub1 ht))
      have hadm := liftHead_admissible hshA ht0 (hcy.mono hsub1) (fun t ht => hrt t (hsub1 ht))
        (fun t ht => hPt t (hsub1 ht)) (fun t ht => hlt' t (hsub1 ht)) (fun t ht => hdt t (hsub1 ht)) (hv0 L) hL b0
      obtain ⟨hVc, hPc, hy1, hV1, hP1⟩ := liftHead_end ht0 hcy hdt (hv0 L) hL b0
      have hyg' : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), yg t = y t :=
        fun t ht => hyg t (by rw [hs', he'] at ht; exact ht)
      have hsyy : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ),
          (liftHead c.form x (lt.spec.at x) yg hd.t₀ (a0 + L) a0 b0).y t = y t := hyg'
      have hy1' : yg 1 = y 1 := hyg 1 ⟨ht0.2.le, le_rfl⟩
      refine ⟨yg, liftHead c.form x (lt.spec.at x) yg hd.t₀ (a0 + L) a0 b0, y', rfl, hyg', ?_, ⟨?_, hHC _ hsyy⟩,
        liftHead_value_zero b0, liftHead_phase_zero b0,
        liftHead_startLim ht0 (hcy.mono hsub1) (fun t ht => hdt t (hsub1 ht)) (hv0 L) hL b0 hlim,
        fun h' => (hnoanch h').elim, ?_, fun h' => (hnoanch h').elim,
        fun ch' hd' zr' tauS' cert' h' => ⟨a0 + L, by rw [hh] at h'; cases h'; rfl⟩,
        fun _ => ⟨by rw [← hy1']; exact hy1, hV1, hP1⟩⟩
      · exact legLiftOk_mk lt hres0 hsyy h0 hlt hint hadm (by rw [he']; exact hVc) (by rw [he']; exact hPc) hshape
          (fun h' => (hnoanch h').elim)
      · intro ch' tail' zr' tauS' cert' h'; rw [htn] at h'; cases h'
      · intro ch' hd' zr' tauS' cert' h'
        rw [hh] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
        exact ⟨hy' (Or.inl hex), head_limit_root c.form x (lt.spec.at x) zero_lt_one hrt hlim⟩
    · -- a chord chart end
      have hE : lt.endT = tail.t₁ := LegTrack.endT_some htt
      have hte : (lt.endT : ℝ) = tail.t₁ := by rw [hE]
      rw [hs', hte] at hc hsheet hcov hdenAll
      have htmem : tail ∈ lt.pieces := List.mem_of_getLast? hlast
      have hbt := hord tail htmem
      have hh1T : (hd.t₁ : ℝ) ≤ tail.t₁ := by
        have : (hd.t₁ : ℝ) ≤ lt.endT := by exact_mod_cast hb0.2.2
        rwa [hte] at this
      have hat : (hd.t₀ : ℝ) ≤ tail.t₁ := h01p.le.trans hh1T
      have hdiscT : tail.disc.Contains S (y tail.t₁) := (hdisc tail htmem tail.t₁ ⟨ht01.le, le_rfl⟩).1
      obtain ⟨yL, hyL, hcL, hrL, hPL, hlL, hdL, y', hlimL, hy'⟩ := head_glue_root c.form hS st b cert hx lt.spec hd zr tauS
        ch tail.t₁ htd hv h01p h0p hh1T ht1.le hkrh hc hsheet hdisc0 hdisc2 hdenAll
      obtain ⟨yR, hyR, hcR, hrR, hPR, hlR, hdR⟩ := glued_root_from c.form hS st b cert2 hx lt.spec tail zr2 tauS2 ch2
        (hd.t₀ : ℝ) htd2 hv2 hat ht01 ht1 (hkr tail htmem) hc hsheet hdiscT hdenAll
      have hag : ∀ t ∈ Set.Icc (hd.t₀ : ℝ) tail.t₁, yL t = yR t := fun t ht => by rw [hyL t ht, hyR t ht]
      set yg : ℝ → ℂ := fun t => if t ≤ tail.t₁ then yL t else yR t with hygdef
      have hyg : ∀ t ∈ Set.Icc (hd.t₀ : ℝ) tail.t₁, yg t = y t := fun t ht => by
        simp only [hygdef, if_pos ht.2]; exact hyL t ht
      have hT0 : (0 : ℝ) < tail.t₁ := lt_of_lt_of_le h0p hat
      have hcy : ContinuousOn yg (Set.Ioo 0 1) := merge_continuousOn hat ht1 hcL hcR hag h0p
      have hmemL : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≤ tail.t₁ → t ∈ Set.Ioc (0 : ℝ) tail.t₁ := fun t ht h => ⟨ht.1, h⟩
      have hmemR : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ¬ t ≤ tail.t₁ → t ∈ Set.Ico (hd.t₀ : ℝ) 1 := fun t ht h =>
        ⟨le_trans hat (not_le.1 h).le, ht.2⟩
      have hrt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c.form.poly.eval x ((lt.spec.at x).point t) (yg t) = 0 := fun t ht => by
        by_cases h : t ≤ tail.t₁
        · simp only [hygdef, if_pos h]; exact hrL t (hmemL t ht h)
        · simp only [hygdef, if_neg h]; exact hrR t (hmemR t ht h)
      have hPt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (c.form.poly.pder .y).eval x ((lt.spec.at x).point t) (yg t) ≠ 0 :=
        fun t ht => by
          by_cases h : t ≤ tail.t₁
          · simp only [hygdef, if_pos h]; exact hPL t (hmemL t ht h)
          · simp only [hygdef, if_neg h]; exact hPR t (hmemR t ht h)
      have hlt' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, cpolyAt c.form.poly.lead x ((lt.spec.at x).point t) ≠ 0 := fun t ht => by
        by_cases h : t ≤ tail.t₁
        · exact hlL t (hmemL t ht h)
        · exact hlR t (hmemR t ht h)
      have hdt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c.form.secondDerivative.den.eval x ((lt.spec.at x).point t) (yg t) ≠ 0 :=
        fun t ht => by
          by_cases h : t ≤ tail.t₁
          · simp only [hygdef, if_pos h]; exact hdL t (hmemL t ht h)
          · simp only [hygdef, if_neg h]; exact hdR t (hmemR t ht h)
      have hlim : Filter.Tendsto yg (nhdsWithin 0 (Set.Ioi 0)) (nhds y') := by
        refine hlimL.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hT0] with t ht
        simp only [hygdef, if_pos ht.2.le]
      obtain ⟨L, hL⟩ := hLim yg (fun t ht => hyg t (by rw [hte] at ht; exact ht)) hcy hrt hPt
      have hadm := liftHead_admissible hshA ht0 hcy hrt hPt hlt' hdt (hv0 L) hL b0
      obtain ⟨hVc, hPc⟩ := liftHead_cont_Icc ht0 hcy hdt (hv0 L) hL b0 (T := tail.t₁) ht1
      obtain ⟨hVI, hPI⟩ := liftHead_cont_Ico ht0 hcy hdt (hv0 L) hL b0
      have hyg' : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), yg t = y t :=
        fun t ht => hyg t (by rw [hs', hte] at ht; exact ht)
      have hsyy : ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ),
          (liftHead c.form x (lt.spec.at x) yg hd.t₀ (a0 + L) a0 b0).y t = y t := hyg'
      refine ⟨yg, liftHead c.form x (lt.spec.at x) yg hd.t₀ (a0 + L) a0 b0, y', rfl, hyg', ?_, ⟨?_, hHC _ hsyy⟩,
        liftHead_value_zero b0, liftHead_phase_zero b0,
        liftHead_startLim ht0 hcy hdt (hv0 L) hL b0 hlim, fun h' => (hnoanch h').elim, ?_,
        fun h' => (hnoanch h').elim, fun ch' hd' zr' tauS' cert' h' => ⟨a0 + L, by rw [hh] at h'; cases h'; rfl⟩,
        fun h => by rw [htt] at h; cases h⟩
      · exact legLiftOk_mk lt hres0 hsyy h0 hlt hint hadm (by rw [hte]; exact hVc) (by rw [hte]; exact hPc) hshape
          (fun h' => (hnoanch h').elim)
      · intro ch' tail' zr' tauS' cert' h'
        rw [htt] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
        have hsp : (0 : ℝ) < (lt.startT : ℝ) := by rw [hs']; exact h0p
        have hs0 : (lt.startT : ℝ) ≤ tail.t₀ := by exact_mod_cast hbt.1
        have h00 : (0 : ℝ) ≤ tail.t₀ := le_trans hsp.le hs0
        have hdiscT' : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S
            ((liftHead c.form x (lt.spec.at x) yg hd.t₀ (a0 + L) a0 b0).y t) := fun t ht => by
          show tail.disc.Contains S (yg t)
          rw [hyg t ⟨by rw [hs'] at hs0; exact le_trans hs0 ht.1.le, ht.2.le⟩]
          exact (hdisc tail htmem t ⟨ht.1.le, ht.2.le⟩).1
        have hsubI : Set.Ico (tail.t₁ : ℝ) 1 ⊆ Set.Ico 0 1 := fun t ht => ⟨hT0.le.trans ht.1, ht.2⟩
        exact ⟨fun _ => ⟨htd2, hkr tail htmem, TailWin.of_lift hsh hadm h00 ht01 ht1 hdiscT' (hVI.mono hsubI)
          (hPI.mono hsubI), hVI, hPI, fun h' => (hnoanch h').elim⟩, fun hr => absurd hr hsh⟩
      · intro ch' hd' zr' tauS' cert' h'
        rw [hh] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
        exact ⟨hy' (Or.inl hex), head_limit_root c.form x (lt.spec.at x) hT0 (fun t ht => hrt t ⟨ht.1, ht.2.trans_lt ht1⟩) hlim⟩
    · exact absurd hray hsh

/-- Consecutive lifts: linked at the corner, and the end values of one are the start values of the next. -/
def RouteChain : List (Leg × SheetLift) → Prop
  | [] => True
  | [_] => True
  | p :: q :: r => (LinkOK (p, q) ∧ p.2.value 1 = q.2.value 0 ∧ p.2.phase 1 = q.2.phase 0) ∧
      RouteChain (q :: r)

theorem RouteChain.zip : ∀ (ps : List (Leg × SheetLift)), RouteChain ps → ∀ pq ∈ ps.zip ps.tail, LinkOK pq
  | [], _, pq, h => by simp at h
  | [_], _, pq, h => by simp at h
  | p :: q :: r, ⟨hl, hc⟩, pq, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact hl.1
    · exact RouteChain.zip (q :: r) hc pq (by simpa using h)

/-- The lifts of a route of legs at `x`: each leg lifted by `liftOf` from its root, the start constants of a
leg being the end values `F'(1)`, `F(1)` of the previous one (as `RouteChain` requires). -/
noncomputable def routeLifts {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) :
    List (LegSpec n) → List (ℝ → ℂ) → ℂ → ℂ → List (Leg × SheetLift)
  | l :: ls, y :: ys, c1, c0 =>
    (l.at x, liftOf f x (l.at x) y c1 c0) ::
      routeLifts f x ls ys ((liftOf f x (l.at x) y c1 c0).value 1) ((liftOf f x (l.at x) y c1 c0).phase 1)
  | _, _, _, _ => []

theorem IntrinsicSolvedCurveData.trackFrom_sound {n S : ℕ} (hS : 0 < S) (c : IntrinsicSolvedCurveData n)
    (st : Settings) (b : CertifiedParameters n) {x : Fin n → ℝ} (hx : b.Mem x)
    {cs : List Cluster} {RC : ℕ} {lp : Option ℕ} :
    ∀ (legs : List (LegSpec n)) (prev : Option (FBall × ClosedFormComplexExpr n)) (tr : List (LegTrack n))
      (yin a0 b0 : ℂ), c.trackFrom st S (b.toBalls S) cs RC lp prev legs = some tr →
      (∀ d fin, prev = some (d, fin) → d.Contains S yin ∧ c.form.poly.eval x (cpt x fin) yin = 0) →
      tr.map LegTrack.spec = legs ∧
      (∀ lt ∈ tr, piecesDenOk S c.form.secondDerivative (b.toBalls S) lt.spec lt.pieces = true) ∧
      TailsLast tr ∧
      (∀ d fin, prev = some (d, fin) → ∀ lt ∈ tr, lt.head = none) ∧ (∀ lt ∈ tr.tail, lt.head = none) ∧
      ∃ ps : List (Leg × SheetLift), List.Forall₂ (LegLiftOk S c.form x) tr ps ∧
        List.Forall₂ (TailOk S c.form x (b.toBalls S)) tr ps ∧
        RouteChain ps ∧
        (∀ p ∈ ps.head?, ∃ y0, p.2.StartLim y0 a0 b0 ∧ p.2.value 0 = a0 ∧ p.2.phase 0 = b0 ∧
          (∀ d fin, prev = some (d, fin) → y0 = yin) ∧
          (prev = none → ∃ z₀ sel, c.baseAt x c.marking.startPlace = some z₀ ∧
            c.placeSelector c.marking.startPlace = some sel ∧ sel.IsRootAt c.form.poly x z₀ y0 ∧
            ∀ y₂, sel.IsRootAt c.form.poly x z₀ y₂ → y₂ = y0) ∧
          (prev = none → (c.form.poly.pder .y).eval x (p.1.point 0) y0 = 0 →
            p.2.StartSide a0 (c.entrySign x) c.marking.side.sign) ∧
          (prev = none → ∀ y₀, Filter.Tendsto p.2.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) →
            c.form.SheetAtStart x p.1 y₀
              (fun s' => HasFinitePartAt s'.value a0 ∧ ((c.form.poly.pder .y).eval x (p.1.point 0) y₀ = 0 →
                s'.StartSide a0 (c.entrySign x) c.marking.side.sign)))) ∧
        ∃ ys : List (ℝ → ℂ), List.Forall₂ (fun lt yg => ∃ y,
            TrackRes S c.form.poly x lt.spec lt.pieces lt.startT lt.endT y ∧
            ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), yg t = y t) tr ys ∧
          ((∀ lt ∈ tr, lt.head = none) → ps = routeLifts c.form x legs ys a0 b0) ∧
          (∀ p ∈ ps.head?, ps.tail = routeLifts c.form x legs.tail ys.tail (p.2.value 1) (p.2.phase 1)) ∧
          (∀ p ∈ ps.head?, ∀ lt ∈ tr.head?, ∀ yg ∈ ys.head?, ∀ ch hd zr tauS cert,
            lt.head = some (ch, hd, zr, tauS, cert) →
            ∃ v₀, p.2 = liftHead c.form x (lt.spec.at x) yg hd.t₀ v₀ a0 b0) ∧
          (∀ lt ∈ tr.head?, ∃ y, c.HeadFacts st S (b.toBalls S) x lt y) := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  intro legs
  induction legs with
  | nil =>
    intro prev tr yin a0 b0 h hin
    simp only [IntrinsicSolvedCurveData.trackFrom, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp, trivial, by simp, by simp, [], List.Forall₂.nil, List.Forall₂.nil, trivial, by simp, [],
      List.Forall₂.nil, fun _ => rfl, by simp, by simp, by simp⟩
  | cons l rest ih =>
    intro prev tr yin a0 b0 h hin
    unfold IntrinsicSolvedCurveData.trackFrom at h
    obtain ⟨⟨lt, nxt⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨tr', htr', rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨hspec, hden, hkr, y, hres, hend, hnxt, hnxt', hyin, hnone, hhead⟩ :=
      c.trackOne_sound hS st hxs h1 yin hin
    subst hspec
    obtain ⟨yg, s, y', hsy, hyg, hLok, hTok, hv0, hp0, hsl, hy'0, hy'h, hsLift, hsHead, hel⟩ :=
      legLift_exists hS c st b hx lt hres hden hkr hend hhead a0 b0
    -- the start of the leg: its limit root is the start place's root (a regular start) or the exact ordinate (a head)
    have hheadout : ∃ y0, s.StartLim y0 a0 b0 ∧ s.value 0 = a0 ∧ s.phase 0 = b0 ∧
        (∀ d fin, prev = some (d, fin) → y0 = yin) ∧
        (prev = none → ∃ z₀ sel, c.baseAt x c.marking.startPlace = some z₀ ∧
          c.placeSelector c.marking.startPlace = some sel ∧ sel.IsRootAt c.form.poly x z₀ y0 ∧
          ∀ y₂, sel.IsRootAt c.form.poly x z₀ y₂ → y₂ = y0) ∧
        (prev = none → (c.form.poly.pder .y).eval x ((lt.spec.at x).point 0) y0 = 0 →
          s.StartSide a0 (c.entrySign x) c.marking.side.sign) ∧
        (prev = none → ∀ y₀, Filter.Tendsto s.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) →
          c.form.SheetAtStart x (lt.spec.at x) y₀ (fun s' => HasFinitePartAt s'.value a0 ∧ ((c.form.poly.pder .y).eval x ((lt.spec.at x).point 0) y₀ = 0 → s'.StartSide a0 (c.entrySign x) c.marking.side.sign))) := by
      rcases lt.head_cases with hh | ⟨ch, hd, zr, tauS, cert, hh⟩
      · refine ⟨y', hsl, hv0, hp0, fun d fin hp => ?_, fun hp => ?_, fun _ hP => ?_,
          fun _ y₀ hy => c.form.sheetAtStart_of_simple x _ (hLok.simple0 hh y₀ hy) _⟩
        · obtain ⟨-, hy0⟩ := hyin d fin hp
          rw [hy'0 hh]; exact hy0
        · obtain ⟨z₀, sel, hb1, hs1, hroot, huq⟩ := hnone hp hh
          exact ⟨z₀, sel, hb1, hs1, by rw [hy'0 hh]; exact hroot, fun y₂ h2 => by rw [hy'0 hh]; exact huq y₂ h2⟩
        · exact absurd hP (hLok.simple0 hh y' hsl.1)
      · obtain ⟨hcpt, hpe⟩ := hy'h ch hd zr tauS cert hh
        refine ⟨y', hsl, hv0, hp0, fun d fin hp => ?_, fun hp => ?_, fun _ _ => ?_, fun _ y₀ _ => ?_⟩
        · obtain ⟨hnh, -⟩ := hyin d fin hp
          rw [hh] at hnh; cases hnh
        · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨y0e, e, k, hsel, hy0e, hbase⟩, hstartpt, -⟩ :=
            hhead ch hd zr tauS cert hh
          have hpt : (lt.spec.at x).point 0 = cpt x ch.a := by rw [LegSpec.point_zero]; exact hstartpt
          refine ⟨cpt x ch.a, PlaceSelector.exact y0e e k, hbase x, hsel, ⟨by rw [← hpt]; exact hpe, by rw [hcpt, hy0e]⟩,
            fun y₂ h2 => by rw [hcpt, hy0e]; exact h2.2⟩
        · obtain ⟨hhp, hshape, -, htd, hvalid, -, -, -, -, -, -, -, -, -, hside⟩ := hhead ch hd zr tauS cert hh
          obtain ⟨htd', h0p, h01p, h1p, hkrh, -, hdisc⟩ := hTok.2 ch hd zr tauS cert hh
          have hlim : Filter.Tendsto s.value (nhdsWithin 0 (Set.Ioi 0)) (nhds a0) := hsl.2.1
          exact (startSide_head hS c st b cert hx lt.spec hd zr tauS ch htd' hvalid h01p h0p h1p hkrh hside a0).2 s
            hLok.adm hdisc hlim
        · obtain ⟨hhp, hshape, -, htd, hvalid, -, -, -, -, -, -, -, -, -, hside⟩ := hhead ch hd zr tauS cert hh
          obtain ⟨htd', h0p, h01p, h1p, hkrh, -, hdisc⟩ := hTok.2 ch hd zr tauS cert hh
          by_cases hP : (c.form.poly.pder .y).eval x ((lt.spec.at x).point 0) y₀ = 0
          · rintro s₁ s₂ h₁ h₂ hy₁ hy₂ ⟨fp₁, P₁⟩ ⟨fp₂, P₂⟩
            exact (startSide_head hS c st b cert hx lt.spec hd zr tauS ch htd' hvalid h01p h0p h1p hkrh hside a0).1 y₀
              s₁ s₂ h₁ h₂ hy₁ hy₂ ⟨fp₁, P₁ hP⟩ ⟨fp₂, P₂ hP⟩
          · exact c.form.sheetAtStart_of_simple x _ hP _
    by_cases htn : lt.tail = none
    · -- a chartless leg
      have hE := LegTrack.endT_none htn
      obtain ⟨dEnd, hnx, hdEnd⟩ := hnxt htn
      have hsh : lt.spec.shape ≠ LegShape.ray := hLok.shape htn
      have h1' : (1 : ℝ) ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ) := by
        have := hLok.startT_lt
        rw [hE] at this ⊢
        exact ⟨by exact_mod_cast this.le, by simp⟩
      have hroot1 : c.form.poly.eval x (cpt x lt.spec.finish) (y 1) = 0 := by
        have := (hres.2.1 _ h1').2
        simpa [LegSpec.point_one lt.spec x hsh] using this
      have hin' : ∀ d fin, nxt = some (d, fin) →
          d.Contains S (y 1) ∧ c.form.poly.eval x (cpt x fin) (y 1) = 0 := by
        intro d fin hd
        rw [hnx] at hd
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
        exact ⟨hdEnd, hroot1⟩
      obtain ⟨hmap, hdens, hTL, hC1, -, ps', hF2, hT2, hzip, hhead', ys', hys', hps', -, -, -⟩ :=
        ih nxt tr' (y 1) (s.value 1) (s.phase 1) htr' hin'
      obtain ⟨hely, helv, help⟩ := hel htn
      refine ⟨?_, ?_, ?_, ?_, ?_, (lt.spec.at x, s) :: ps', List.Forall₂.cons hLok hF2, List.Forall₂.cons hTok hT2,
        ?_, ?_, yg :: ys', List.Forall₂.cons ⟨y, hres, hyg⟩ hys', ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, hmap]
      · intro lt' hlt'
        rcases List.mem_cons.1 hlt' with rfl | hm
        · exact hden
        · exact hdens lt' hm
      · cases tr' with
        | nil => trivial
        | cons q r => exact ⟨htn, hTL⟩
      · intro d fin hp lt' hm
        rcases List.mem_cons.1 hm with rfl | hm'
        · exact (hyin d fin hp).1
        · exact hC1 dEnd lt.spec.finish (by rw [hnx]) lt' hm'
      · intro lt' hm
        exact hC1 dEnd lt.spec.finish (by rw [hnx]) lt' (by simpa using hm)
      · cases ps' with
        | nil => exact trivial
        | cons q qs =>
          obtain ⟨y0, hsl', hv', hp', hy0, -⟩ := hhead' q (by simp)
          have hy0' : y0 = y 1 := hy0 dEnd lt.spec.finish (by rw [hnx])
          rw [hy0'] at hsl'
          exact ⟨⟨⟨y 1, s.value 1, s.phase 1, hely, hsl'.1, helv, hsl'.2.1, help, hsl'.2.2⟩,
            hv'.symm, hp'.symm⟩, hzip⟩
      · intro p hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
        subst hp
        exact hheadout
      · intro hnh
        have hlh : lt.head = none := hnh lt (List.mem_cons_self ..)
        have hnh' : ∀ lt' ∈ tr', lt'.head = none := fun lt' hm => hnh lt' (List.mem_cons_of_mem _ hm)
        have hs := hsLift hlh
        subst hs
        simp only [routeLifts]
        rw [hps' hnh']
      · intro p hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
        subst hp
        simp only [List.tail_cons]
        exact hps' (fun lt' hm => hC1 dEnd lt.spec.finish (by rw [hnx]) lt' hm)
      · intro p hp lt' hlt' yg' hyg' ch hd zr tauS cert hh
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp hlt' hyg'
        subst hp hlt' hyg'
        exact hsHead ch hd zr tauS cert hh
      · intro lt' hlt'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hlt'
        subst hlt'
        exact ⟨y, hhead⟩
    · -- the chart-ended last leg: a chord end or a ray end
      obtain ⟨hnx, hL⟩ := hnxt' htn
      have hrest : rest = [] := by simpa using hL
      subst hrest
      have htr'0 : tr' = [] := by
        simp only [IntrinsicSolvedCurveData.trackFrom, Option.some.injEq] at htr'
        exact htr'.symm
      subst htr'0
      refine ⟨by simp, by simpa using hden, trivial,
        fun d fin hp lt' hm => by rcases List.mem_singleton.1 hm with rfl; exact (hyin d fin hp).1, by simp,
        [(lt.spec.at x, s)],
        List.Forall₂.cons hLok List.Forall₂.nil, List.Forall₂.cons hTok List.Forall₂.nil, trivial, ?_,
        [yg], List.Forall₂.cons ⟨y, hres, hyg⟩ List.Forall₂.nil, ?_, ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
        subst hp
        exact hheadout
      · intro hnh
        have hlh : lt.head = none := hnh lt (List.mem_cons_self ..)
        simp only [routeLifts]
        rw [hsLift hlh]
      · intro p _
        simp [routeLifts]
      · intro p hp lt' hlt' yg' hyg' ch hd zr tauS cert hh
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp hlt' hyg'
        subst hp hlt' hyg'
        exact hsHead ch hd zr tauS cert hh
      · intro lt' hlt'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hlt'
        subst hlt'
        exact ⟨y, hhead⟩


/-! ### Congruence of the realisation integral under `PieceAgree` -/

theorem finitePart_congr {I J : ℝ → ℂ} (h : ∀ ε : ℝ, 0 < ε → I ε = J ε) : finitePart I = finitePart J := by
  have key : ∀ e P r L, HasFinitePartE e I P r L ↔ HasFinitePartE e J P r L := by
    intro e P r L
    unfold HasFinitePartE
    refine and_congr_right fun _ => Filter.tendsto_congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [h ε hε]
  unfold finitePart
  simp only [key]

theorem Leg.interior_ae_eq_domain (l : Leg) :
    l.interior =ᵐ[MeasureTheory.volume] l.domain := by
  rcases hs : l.shape with _ | _ | _
  · simpa [Leg.interior, Leg.domain, hs] using MeasureTheory.Ioo_ae_eq_Icc
  · simpa [Leg.interior, Leg.domain, hs] using MeasureTheory.Ioi_ae_eq_Ici
  · simpa [Leg.interior, Leg.domain, hs] using MeasureTheory.Ioo_ae_eq_Icc

theorem PieceAgree.full_eq {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    {p q : Leg × SheetLift} (h : PieceAgree p q) :
    ∫ t in p.1.domain, f.density x d p.1 p.2 t = ∫ t in q.1.domain, f.density x d q.1 q.2 t := by
  obtain ⟨hl, hint⟩ := h
  rw [← hl]
  calc ∫ t in p.1.domain, f.density x d p.1 p.2 t
      = ∫ t in p.1.interior, f.density x d p.1 p.2 t :=
        (MeasureTheory.setIntegral_congr_set p.1.interior_ae_eq_domain).symm
    _ = ∫ t in p.1.interior, f.density x d p.1 q.2 t := by
        refine MeasureTheory.setIntegral_congr_fun p.1.isOpen_interior.measurableSet (fun t ht => ?_)
        obtain ⟨-, hv, hp⟩ := hint t ht
        simp only [CurveForm.density, hv, hp]
    _ = ∫ t in p.1.domain, f.density x d p.1 q.2 t :=
        MeasureTheory.setIntegral_congr_set p.1.interior_ae_eq_domain

theorem PieceAgree.fp_eq {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    {p q : Leg × SheetLift} (h : PieceAgree p q) :
    finitePart (fun ε : ℝ => ∫ t in (match p.1.shape with
        | .ray => Set.Icc (0 : ℝ) ε⁻¹ | _ => Set.Icc (0 : ℝ) (1 - ε)), f.density x d p.1 p.2 t) =
    finitePart (fun ε : ℝ => ∫ t in (match q.1.shape with
        | .ray => Set.Icc (0 : ℝ) ε⁻¹ | _ => Set.Icc (0 : ℝ) (1 - ε)), f.density x d q.1 q.2 t) := by
  obtain ⟨hl, hint⟩ := h
  rw [← hl]
  apply finitePart_congr
  intro ε hε
  have hm : MeasurableSet (match p.1.shape with
      | .ray => Set.Icc (0 : ℝ) ε⁻¹ | _ => Set.Icc (0 : ℝ) (1 - ε)) := by
    split <;> exact measurableSet_Icc
  have hne : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simp
  refine MeasureTheory.setIntegral_congr_ae hm ?_
  filter_upwards [hne] with t ht0 htA
  have hI : t ∈ p.1.interior := by
    unfold Leg.interior
    rcases hs : p.1.shape with _ | _ | _
    · simp only [hs] at htA
      exact ⟨lt_of_le_of_ne htA.1 (Ne.symm ht0), by linarith [htA.2]⟩
    · simp only [hs] at htA
      exact lt_of_le_of_ne htA.1 (Ne.symm ht0)
    · simp only [hs] at htA
      exact ⟨lt_of_le_of_ne htA.1 (Ne.symm ht0), by linarith [htA.2]⟩
  obtain ⟨-, hv, hp⟩ := hint t hI
  simp only [CurveForm.density, hv, hp]

/-- The integral of a realisation as a recursion on the scored pieces. -/
noncomputable def integralList {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) :
    List (Leg × SheetLift) → ℂ
  | [] => 0
  | [p] => finitePart fun ε : ℝ => ∫ t in
      (match p.1.shape with | .ray => Set.Icc (0 : ℝ) ε⁻¹ | _ => Set.Icc (0 : ℝ) (1 - ε)),
      f.density x d p.1 p.2 t
  | p :: q :: r => (∫ t in p.1.domain, f.density x d p.1 p.2 t) + integralList f x d (q :: r)

theorem integralPlain_eq_integralList {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) :
    ∀ L : List (Leg × SheetLift), integralPlain f x d L = integralList f x d L
  | [] => rfl
  | [p] => rfl
  | p :: q :: r => by
    simp only [integralPlain, integralList]
    rw [integralPlain_eq_integralList f x d (q :: r)]

/-- The realisation integral is the end-cut recursion `integralList` when its start is regular
(`Realisation.StartRegular`; the start is cut as the end is, `Realisation.integral_eq_plain`). -/
theorem Realisation.integral_eq_list {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    (R : Realisation) (hreg : R.StartRegular f x d) : R.integral f x d = integralList f x d R.scored := by
  rw [Realisation.integral_eq_plain f x d R hreg]
  exact integralPlain_eq_integralList f x d _

theorem integralList_congr {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) :
    ∀ {L1 L2 : List (Leg × SheetLift)}, List.Forall₂ PieceAgree L1 L2 →
      integralList f x d L1 = integralList f x d L2
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons (a := p) (b := p') hpp hrest => by
    cases hrest with
    | nil => exact hpp.fp_eq f x d
    | cons hqq hrest' =>
      simp only [integralList]
      rw [hpp.full_eq f x d]
      congr 1
      exact integralList_congr f x d (List.Forall₂.cons hqq hrest')

theorem Realisation.integral_congr {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    {R1 R2 : Realisation} (hp : R1.prefixLen = R2.prefixLen)
    (h : List.Forall₂ PieceAgree R1.pieces R2.pieces) : R1.integral f x d = R2.integral f x d :=
  Realisation.integral_congr_agree f x d hp h

theorem ConstantSpec.evalBall_sound {n S : ℕ} (hS : 0 < S) (k N : ℕ) (c : ConstantSpec n)
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) :
    (c.evalBall S k N xs).Contains S (c.value x) := by
  unfold ConstantSpec.evalBall
  have h1 := cexprEvalBall_sound hS hxs c.expr
  have h2 := FBall.add_sound (ofFrac_rat_sound hS c.piRe) (fballMulI_sound (ofFrac_rat_sound hS c.piIm))
  have h3 := FBall.mul_sound hS h2 (piBall_sound hS k N)
  have h4 := FBall.add_sound h1 h3
  have e : c.value x = cpt x c.expr + ((c.piRe : ℂ) + Complex.I * (c.piIm : ℂ)) * (Real.pi : ℂ) := by
    simp only [ConstantSpec.value, Complex.ofReal_ratCast]
    ring
  rw [e]
  exact h4

theorem LegLiftOk.forall₂_map_fst {n S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} :
    ∀ {tr : List (LegTrack n)} {ps : List (Leg × SheetLift)}, List.Forall₂ (LegLiftOk S f x) tr ps →
      ps.map Prod.fst = (tr.map LegTrack.spec).map (·.at x)
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons hL hr => by
    simp only [List.map_cons, hL.leg, LegLiftOk.forall₂_map_fst hr]

theorem LegLiftOk.forall₂_mem {n S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} :
    ∀ {tr : List (LegTrack n)} {ps : List (Leg × SheetLift)}, List.Forall₂ (LegLiftOk S f x) tr ps →
      ∀ p ∈ ps, ∃ lt ∈ tr, LegLiftOk S f x lt p
  | _, _, List.Forall₂.nil, p, hp => by simp at hp
  | _, _, List.Forall₂.cons hL hr, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact ⟨_, List.mem_cons_self .., hL⟩
    · obtain ⟨lt, hlt, hok⟩ := LegLiftOk.forall₂_mem hr p hp'
      exact ⟨lt, List.mem_cons_of_mem _ hlt, hok⟩

theorem IntrinsicSolvedCurveData.trackRealisation_realises {n : ℕ} (st : Settings)
    (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n) (cls : PeriodClass)
    {tr : List (LegTrack n)} (h : c.trackRealisation st b cls = some tr) {x : Fin n → ℝ} (hx : b.Mem x) :
    ∃ ps : List (Leg × SheetLift),
      List.Forall₂ (LegLiftOk (scaleOf st.bits) c.form x) tr ps ∧ RouteChain ps ∧
      (∀ p ∈ ps.head?, p.2.value 0 = c.startFprime x ∧ p.2.phase 0 = c.startF x) ∧
      c.IsRealisation x (LegChoice.ofBox c b) cls ⟨ps, (c.startRoute cls).length⟩ ∧
      ((∀ p, ps.head? = some p → ∀ y₀,
        Filter.Tendsto p.2.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) →
        c.form.SheetAtStart x p.1 y₀
          (fun s' => HasFinitePartAt s'.value (c.startFprime x) ∧ ((c.form.poly.pder .y).eval x (p.1.point 0) y₀ = 0 →
            s'.StartSide (c.startFprime x) (c.entrySign x) c.marking.side.sign))) ∧
       (∀ p ∈ ps.tail, ∀ y₀,
        Filter.Tendsto p.2.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) → c.form.SheetAtStart x p.1 y₀)) ∧
      (ps ≠ [] → c.StartRootUnique x) ∧
      ∃ ys : List (ℝ → ℂ), List.Forall₂ (fun lt yg => ∃ y,
          TrackRes (scaleOf st.bits) c.form.poly x lt.spec lt.pieces lt.startT lt.endT y ∧
          ∀ t ∈ Set.Icc (lt.startT : ℝ) (lt.endT : ℝ), yg t = y t) tr ys ∧
        ((∀ lt ∈ tr, lt.head = none) →
          ps = routeLifts c.form x (tr.map LegTrack.spec) ys (c.startFprime x) (c.startF x)) ∧
        (∀ p ∈ ps.head?, ps.tail =
          routeLifts c.form x (tr.map LegTrack.spec).tail ys.tail (p.2.value 1) (p.2.phase 1)) ∧
        (∀ p ∈ ps.head?, ∀ lt ∈ tr.head?, ∀ yg ∈ ys.head?, ∀ ch hd zr tauS cert,
          lt.head = some (ch, hd, zr, tauS, cert) →
          ∃ v₀, p.2 = liftHead c.form x (lt.spec.at x) yg hd.t₀ v₀ (c.startFprime x) (c.startF x)) ∧
        (∀ lt ∈ tr.head?, ∃ y, c.HeadFacts st (scaleOf st.bits) (b.toBalls (scaleOf st.bits)) x lt y) ∧
        (∀ lt ∈ tr.tail, lt.head = none) ∧
      List.Forall₂ (TailOk (scaleOf st.bits) c.form x (b.toBalls (scaleOf st.bits))) tr ps ∧ TailsLast tr := by
  have hS := scaleOf_pos st.bits
  have hxs := CertifiedParameters.toBalls_contains hS hx
  unfold IntrinsicSolvedCurveData.trackRealisation at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · obtain ⟨hmap, -, hTL, -, hC2, ps, hF, hT, hchain, hhead, ys, hys, hps, hpt, hpH, hHF⟩ := c.trackFrom_sound hS st b hx _ none tr 0
      (c.startFprime x) (c.startF x) h (by intro d fin hd; simp at hd)
    refine ⟨ps, hF, hchain, ?_, ?_, ?_, ?_, ys, hys, fun hnh => by rw [hps hnh, hmap],
      fun p hp => by rw [hpt p hp, hmap], hpH, hHF, hC2, hT, hTL⟩
    · intro p hp
      obtain ⟨y0, -, hv, hph, -⟩ := hhead p hp
      exact ⟨hv, hph⟩
    · refine ⟨?_, rfl, ?_, RouteChain.zip ps hchain, ?_⟩
      · show ps.map Prod.fst = _
        rw [LegLiftOk.forall₂_map_fst hF, hmap, List.map_append, legs_ofBox c b x cls]
        rfl
      · intro p hp
        obtain ⟨lt, -, hok⟩ := LegLiftOk.forall₂_mem hF p hp
        exact hok.adm
      · intro p hp
        obtain ⟨y0, hsl, -, -, -, hnone, hside, -⟩ := hhead p hp
        obtain ⟨z₀, sel, hb, hs, hroot, -⟩ := hnone rfl
        exact ⟨y0, z₀, hb, ⟨sel, hs, hroot⟩, ⟨hsl.1, HasFinitePartAt.of_tendsto hsl.2.1,
          HasFinitePartAt.of_tendsto hsl.2.2⟩, hside rfl⟩
    · refine ⟨fun p hp y₀ hy => ?_, fun p hp y₀ hy => ?_⟩
      · obtain ⟨-, -, -, -, -, -, -, hsh⟩ := hhead p hp
        exact hsh rfl y₀ hy
      · cases hF with
        | nil => simp at hp
        | cons hL hrest =>
          obtain ⟨lt, hlt, hok⟩ := LegLiftOk.forall₂_mem hrest p hp
          exact c.form.sheetAtStart_of_simple x _ (hok.simple0 (hC2 lt hlt) y₀ hy) _
    · intro hne
      obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨y0, -, -, -, -, hnone, -⟩ := hhead p (by simp)
      obtain ⟨z₀, sel, hb, hs, hroot, huq⟩ := hnone rfl
      intro z₀' y₁ y₂ sel' hb' hs' h1 h2
      have hz : z₀' = z₀ := Option.some.inj (hb'.symm.trans hb)
      have hse : sel' = sel := Option.some.inj (hs'.symm.trans hs)
      subst hz
      subst hse
      rw [huq y₁ h1, huq y₂ h2]

/-- Every scored leg starts at its first piece: at `t = 0` outside every cluster disc, or at the head piece of an
integrable branch start (the head is the chart's). -/
def LegTrack.startRegular {n : ℕ} (S : ℕ) (xs : Fin n → FBall) (cs : List Cluster) (t : LegTrack n) : Bool :=
  match t.pieces.head? with
  | none => true
  | some p => decide (p.t₀ = t.startT) || (cs.find? fun cl => fballSubset (t.spec.pointBall S xs 0) cl.disc).isNone

/-! ## Enclosures (D073) -/

structure ValueEnclosure where
  ok : Bool
  value : RatInterval

structure RowEnclosure (n : ℕ) extends ValueEnclosure where
  partials : Fin n → RatInterval

/-- One leg of the tracked integral: add the leg integral (scored legs), carry `F'` and `F` at its end. A leg
with a head adds the head ball (the finite part of the head, `headConsts?`); with a chart tail adds, to the tube integral over `[0, t₁]`, the finite part of the tail
(`tailBall?`: all four differentials; it abstains, hence the row does, unless every computed check passes). -/
def integralStep {n : ℕ} (S : ℕ) (st : Settings) (c : IntrinsicSolvedCurveData n) (xs : Fin n → FBall)
    (cs : List Cluster) (pre : ℕ) (d : ClosedFormDifferential) (acc : Option (FBall × FBall × FBall))
    (il : ℕ × LegTrack n) : Option (FBall × FBall × FBall) :=
  acc.bind fun (tot, f1, f0) =>
    let t := il.2
    if il.1 ≥ pre && !t.startRegular S xs cs then none else
    (headConsts? S st c.form xs t d f1 f0).bind fun (g1, g0, Bh) =>
    (legIntegralEnclosure? S st c.form.poly c.form.secondDerivative xs t.spec t.pieces d (g1, g0)).bind
      fun (I, f1', f0') =>
        match t.tail with
        | none => some (if il.1 ≥ pre then FBall.add tot (FBall.add Bh I) else tot, f1', f0')
        | some (ch, tail, zr, tauS, cert) =>
          (tailBallAny? S st c.form xs t.spec ch tail zr tauS cert d f1' f0').map fun B =>
            (if il.1 ≥ pre then FBall.add (FBall.add tot (FBall.add Bh I)) B else tot, f1', f0')

/-- The enclosure of the integral of a differential along a tracked route (scored legs only). It abstains for a
route with a head: the realisation integral is identified with the tracked one by uniqueness of the lift
(`realisation_unique`), which needs a simple start root; at a branch start that is the side clause of the next
item (DF05/SIDE.md), after which this guard is removed. (`integralFold_sound` holds with heads.) -/
def trackIntegral? {n : ℕ} (S : ℕ) (st : Settings) (c : IntrinsicSolvedCurveData n) (xs : Fin n → FBall)
    (cs : List Cluster) (tr : List (LegTrack n)) (pre : ℕ) (d : ClosedFormDifferential) :
    Option FBall :=
  (((List.range tr.length).zip tr).foldl (integralStep S st c xs cs pre d)
    (some (FBall.zero, c.form.derivativeConstant.evalBall S st.newtonIters st.taylorTerms xs,
      c.form.phaseConstant.evalBall S st.newtonIters st.taylorTerms xs))).map (·.1)

theorem trackIntegral?_eq_some {n : ℕ} {S : ℕ} {st : Settings} {c : IntrinsicSolvedCurveData n}
    {xs : Fin n → FBall} {cs : List Cluster} {tr : List (LegTrack n)} {pre : ℕ} {d : ClosedFormDifferential}
    {I : FBall} (h : trackIntegral? S st c xs cs tr pre d = some I) :
    ∃ out : FBall × FBall × FBall,
      ((List.range' 0 tr.length).zip tr).foldl (integralStep S st c xs cs pre d)
        (some (FBall.zero, c.form.derivativeConstant.evalBall S st.newtonIters st.taylorTerms xs,
          c.form.phaseConstant.evalBall S st.newtonIters st.taylorTerms xs)) = some out ∧ out.1 = I := by
  unfold trackIntegral? at h
  obtain ⟨out, hout, hI⟩ := Option.map_eq_some_iff.1 h
  rw [List.range_eq_range'] at hout
  exact ⟨out, hout, hI⟩

/-- The phase of a piece of a realisation does not vanish on the closed leg (interior values and both end
limits): the condition under which the logarithmic differential `dF / F` has a differentiable (indeed a
well-defined) integral. -/
def PhaseNonvanishing (p : Leg × SheetLift) : Prop :=
  (∀ t ∈ p.1.interior, p.2.phase t ≠ 0) ∧
    (∀ w, Filter.Tendsto p.2.phase (nhdsWithin 0 (Set.Ioi 0)) (nhds w) → w ≠ 0) ∧
    (∀ w, Filter.Tendsto p.2.phase (nhdsWithin 1 (Set.Iio 1)) (nhds w) → w ≠ 0)

/-- The computed route check, for EVERY differential: the tracked integral enclosure exists
(`trackIntegral? .. d = some _`). It certifies that every chart or ray tail has its finite part (`tailBall?`
/ `tailBallRay?`, all four differentials) and, for a logarithmic differential `dF / F`, `F ≠ 0` on every piece
(`F.inv?` step; `phaseCheck_phase`). -/
def phaseCheck {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n) (st : Settings)
    (cls : PeriodClass) (d : ClosedFormDifferential) : Bool :=
  ((c.trackRealisation st b cls).bind fun tr =>
    trackIntegral? (scaleOf st.bits) st c (b.toBalls (scaleOf st.bits))
      (clustersOf (scaleOf st.bits) st (b.toBalls (scaleOf st.bits))
        (singularW c.form.poly c.form.secondDerivative))
      tr (c.startRoute cls).length d).isSome

theorem ite_none_eq_some {α : Type*} {p : Prop} [Decidable p] {a : Option α} {v : α}
    (h : (if p then a else none) = some v) : a = some v := by
  split at h
  · exact h
  · simp at h

/-- Computed route check of a row (D072): log terms positive on the box, every period term has a tracked
realisation and passes `phaseCheck`. -/
def routeAdmissible {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n) (st : Settings)
    (r : NormalizationRow n) : Bool :=
  logTermsPositive b r && r.periodTerms.all fun t =>
    (c.trackRealisation st b t.pathClass).isSome && phaseCheck c b st t.pathClass t.differential

/-- T24: a tracked route is realised (T11, T30 content: `trackRealisation_realises`) and log terms are positive. -/
theorem routeAdmissible_sound {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (st : Settings) (r : NormalizationRow n) (h : routeAdmissible c b st r = true) {x : Fin n → ℝ}
    (hx : b.Mem x) :
    (∀ t ∈ r.periodTerms, c.Regular x (LegChoice.ofBox c b) t.pathClass) ∧
    (∀ l ∈ r.logTerms, 0 < sturmScalarValue x l.2) := by
  unfold routeAdmissible at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hl, hp⟩ := h
  refine ⟨fun t ht => ?_, logTermsPositive_sound b r hl hx⟩
  have h2 := (List.all_eq_true.1 hp t ht)
  rw [Bool.and_eq_true] at h2
  obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.1 h2.1
  obtain ⟨ps, -, -, -, hR, -⟩ := c.trackRealisation_realises st b t.pathClass htr hx
  exact ⟨_, hR⟩

/-- The value of a period term as a real interval. -/
def periodTermEnclosure? {n : ℕ} (st : Settings) (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (t : PeriodTerm) : Option RatInterval :=
  let S := scaleOf st.bits
  let xs := b.toBalls S
  let W := singularW c.form.poly c.form.secondDerivative
  let cs := clustersOf S st xs W
  (c.trackRealisation st b t.pathClass).bind fun tr =>
    (trackIntegral? S st c xs cs tr (c.startRoute t.pathClass).length t.differential).map fun I =>
      RatInterval.scale t.coefficient
        (match t.component with
         | .real => fballReInterval S I
         | .imaginary => fballImInterval S I)

/-- The value enclosure of a row (general route; no partials). -/
def valueEnclosureOf {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n) (st : Settings)
    (r : NormalizationRow n) : ValueEnclosure :=
  let S := scaleOf st.bits
  let periods := r.periodTerms.map (periodTermEnclosure? st c b)
  let logs := r.logTerms.map (logTermEnclosure? st b)
  let pi : RatInterval := fballReInterval S (piBall S st.newtonIters st.taylorTerms)
  if routeAdmissible c b st r && periods.all Option.isSome && logs.all Option.isSome then
    let parts : List RatInterval :=
      periods.filterMap id ++ logs.filterMap id ++
        [scalarEnclosure b r.algebraicTerm, RatInterval.scale r.piTerm pi]
    ⟨true, parts.foldl RatInterval.add ⟨0, 0⟩⟩
  else ⟨false, ⟨0, 0⟩⟩

/-- The integral link (T30): the tracked integral of a route enclosing check encloses the realisation integral. -/
def TrackIntegralLink {n : ℕ} (st : Settings) (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (x : Fin n → ℝ) : Prop :=
  ∀ (cls : PeriodClass) (d : ClosedFormDifferential) (tr : List (LegTrack n)) (I0 : FBall),
    c.trackRealisation st b cls = some tr →
    trackIntegral? (scaleOf st.bits) st c (b.toBalls (scaleOf st.bits))
      (clustersOf (scaleOf st.bits) st (b.toBalls (scaleOf st.bits))
        (singularW c.form.poly c.form.secondDerivative)) tr (c.startRoute cls).length d = some I0 →
    I0.Contains (scaleOf st.bits)
      ((c.realisation x (LegChoice.ofBox c b) cls).integral c.form x d)

/-- The scored sum of the leg integrals, from leg index `k`. -/
noncomputable def sumFrom {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) (pre : ℕ) :
    ℕ → List (Leg × SheetLift) → ℂ
  | _, [] => 0
  | k, p :: r => (if pre ≤ k then ∫ t in p.1.domain, f.density x d p.1 p.2 t else 0) +
      sumFrom f x d pre (k + 1) r

/-- The phase of a lift has no zero in the interior of the leg and none at either end limit. -/
def PhaseGood (p : Leg × SheetLift) : Prop :=
  (∀ t ∈ p.1.interior, p.2.phase t ≠ 0) ∧
  (∀ w, Filter.Tendsto p.2.phase (nhdsWithin 0 (Set.Ioi 0)) (nhds w) → w ≠ 0) ∧
  (∀ w, Filter.Tendsto p.2.phase (nhdsWithin 1 (Set.Iio 1)) (nhds w) → w ≠ 0)

theorem phaseGood_of {p : Leg × SheetLift} (hsh : p.1.shape ≠ LegShape.ray)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.2.phase t ≠ 0)
    (hc : ContinuousOn p.2.phase (Set.Icc 0 1)) : PhaseGood p := by
  refine ⟨fun t ht => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [Leg.interior_of_ne_ray hsh] at ht
    exact hz t ⟨ht.1.le, ht.2.le⟩
  · have hI2 : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self
    have hq0 := ((hc 0 ⟨le_rfl, zero_le_one⟩).tendsto).mono_left (nhdsWithin_le_iff.2 hI2)
    rw [tendsto_nhds_unique hw hq0]
    exact hz 0 ⟨le_rfl, zero_le_one⟩
  · have hI2 : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Icc_self
    have hq1 := ((hc 1 ⟨zero_le_one, le_rfl⟩).tendsto).mono_left (nhdsWithin_le_iff.2 hI2)
    rw [tendsto_nhds_unique hw hq1]
    exact hz 1 ⟨zero_le_one, le_rfl⟩

/-- The scored sum of a route, in the shape of `Realisation.integral`: every leg but the last by its full
integral, the last by `legFP`; legs of index `< pre` are not scored. -/
noncomputable def sumFromFP {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) (pre : ℕ) :
    ℕ → List (Leg × SheetLift) → ℂ
  | _, [] => 0
  | k, [p] => if pre ≤ k then legFP f x d p else 0
  | k, p :: q :: r => (if pre ≤ k then ∫ t in p.1.domain, f.density x d p.1 p.2 t else 0) +
      sumFromFP f x d pre (k + 1) (q :: r)

theorem sumFromFP_cons {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) (pre k : ℕ)
    (p : Leg × SheetLift) (ps' : List (Leg × SheetLift)) (w : ℂ)
    (h1 : ps' = [] → w = legFP f x d p)
    (h2 : ps' ≠ [] → w = ∫ t in p.1.domain, f.density x d p.1 p.2 t) :
    sumFromFP f x d pre k (p :: ps') = (if pre ≤ k then w else 0) + sumFromFP f x d pre (k + 1) ps' := by
  cases ps' with
  | nil => simp [sumFromFP, h1 rfl]
  | cons q r => simp only [sumFromFP]; rw [h2 (by simp)]

theorem sumFromFP_eq {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) (pre : ℕ) :
    ∀ (ps : List (Leg × SheetLift)) (k : ℕ),
      sumFromFP f x d pre k ps = integralList f x d (ps.drop (pre - k))
  | [], k => by simp [sumFromFP, integralList]
  | [p], k => by
    rcases Nat.lt_or_ge k pre with hk | hk
    · have h1 : 1 ≤ pre - k := by omega
      have : [p].drop (pre - k) = [] := List.drop_eq_nil_of_le (by simpa using h1)
      rw [this]
      simp [sumFromFP, integralList, not_le.2 hk]
    · have h0 : pre - k = 0 := by omega
      rw [h0, List.drop_zero]
      simp [sumFromFP, integralList, hk, legFP]
      rfl
  | p :: q :: r, k => by
    rcases Nat.lt_or_ge k pre with hk | hk
    · have e : pre - k = (pre - (k + 1)) + 1 := by omega
      rw [e, List.drop_succ_cons, ← sumFromFP_eq f x d pre (q :: r) (k + 1)]
      simp [sumFromFP, not_le.2 hk]
    · have h0 : pre - k = 0 := by omega
      have h1 : pre - (k + 1) = 0 := by omega
      rw [h0, List.drop_zero]
      simp only [sumFromFP, integralList, if_pos hk]
      rw [sumFromFP_eq f x d pre (q :: r) (k + 1), h1, List.drop_zero]

/-- The last leg's finite part splits at the chart cut `te`: the tube integral plus the finite part of the tail. -/
theorem lastFP_chart {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) (p : Leg × SheetLift)
    {te : ℝ} (hte0 : 0 < te) (hte1 : te < 1) (hshape : p.1.shape ≠ LegShape.ray)
    (hcont : ContinuousOn (fun t => f.density x d p.1 p.2 t) (Set.Ico 0 1))
    {e : ℕ} (he : 0 < e) {P : Polynomial ℂ} {r L : ℂ}
    (hFP : HasFinitePartE e (fun ε => ∫ t in te..(1 - ε), f.density x d p.1 p.2 t) P r L) :
    legFP f x d p = (∫ t in (0 : ℝ)..te, f.density x d p.1 p.2 t) + L := by
  set C : ℂ := ∫ t in (0 : ℝ)..te, f.density x d p.1 p.2 t with hC
  have hfp : legFP f x d p = finitePart (fun ε : ℝ => ∫ t in Set.Icc (0 : ℝ) (1 - ε), f.density x d p.1 p.2 t) := by
    unfold legFP
    congr 1
    funext ε
    rcases hs : p.1.shape with _ | _ | _
    · simp only [hs]
    · exact absurd hs hshape
    · simp only [hs]
  rw [hfp]
  have hev : ∀ ε : ℝ, 0 < ε → ε < 1 - te →
      (∫ t in Set.Icc (0 : ℝ) (1 - ε), f.density x d p.1 p.2 t) =
        C + ∫ t in te..(1 - ε), f.density x d p.1 p.2 t := by
    intro ε hε0 hε1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rw [hC, intervalIntegral.integral_add_adjacent_intervals]
    · exact (hcont.mono (fun t ht => ⟨by
        rw [Set.uIcc_of_le hte0.le] at ht; exact ht.1, lt_of_le_of_lt (by
        rw [Set.uIcc_of_le hte0.le] at ht; exact ht.2) hte1⟩)).intervalIntegrable
    · refine (hcont.mono (fun t ht => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact ⟨le_trans hte0.le ht.1, by linarith [ht.2]⟩
  have hFP' : HasFinitePartE e (fun ε => ∫ t in Set.Icc (0 : ℝ) (1 - ε), f.density x d p.1 p.2 t) P r (C + L) := by
    refine ⟨hFP.1, ?_⟩
    have h1 := hFP.2.const_add C
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - te by linarith)] with ε hε
    rw [hev ε hε.1 hε.2]
    ring
  rw [finitePart_eqE he hFP']

/-- The phase of a chart-ended lift is `PhaseGood`: nonvanishing on the tube part `[0, t₁]` and bounded below
on the tail `[t₁, 1)`. -/
theorem phaseGood_chart {p : Leg × SheetLift} {te m : ℝ} (hsh : p.1.shape ≠ LegShape.ray) (hte0 : 0 < te)
    (hte1 : te < 1) (hm : 0 < m)
    (hcP : ContinuousOn p.2.phase (Set.Icc 0 te)) (hz : ∀ t ∈ Set.Icc (0 : ℝ) te, p.2.phase t ≠ 0)
    (hlow : ∀ t ∈ Set.Ico te 1, m ≤ ‖p.2.phase t‖) : PhaseGood p := by
  refine ⟨fun t ht => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [Leg.interior_of_ne_ray hsh] at ht
    rcases le_or_gt t te with h | h
    · exact hz t ⟨ht.1.le, h⟩
    · intro h0
      have := hlow t ⟨h.le, ht.2⟩
      rw [h0, norm_zero] at this
      linarith
  · have hI2 : Set.Icc (0 : ℝ) te ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hte0) Set.Ioo_subset_Icc_self
    have hq0 := ((hcP 0 ⟨le_rfl, hte0.le⟩).tendsto).mono_left (nhdsWithin_le_iff.2 hI2)
    rw [tendsto_nhds_unique hw hq0]
    exact hz 0 ⟨le_rfl, hte0.le⟩
  · intro h0
    have hev : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), m ≤ ‖p.2.phase t‖ := by
      filter_upwards [Ico_mem_nhdsLT hte1] with t ht using hlow t ht
    have := ge_of_tendsto hw.norm hev
    rw [h0, norm_zero] at this
    linarith

/-- The phase of a ray-ended lift is `PhaseGood`: nonvanishing on the tube part `[0, T₁]` and bounded below on
the tail `[T₁, ∞)`; the phase is continuous on the whole ray. -/
theorem phaseGood_ray {p : Leg × SheetLift} {te m : ℝ} (hsh : p.1.shape = LegShape.ray) (hte0 : 0 < te)
    (hm : 0 < m) (hcP : ContinuousOn p.2.phase (Set.Ici 0)) (hz : ∀ t ∈ Set.Icc (0 : ℝ) te, p.2.phase t ≠ 0)
    (hlow : ∀ t ∈ Set.Ici te, m ≤ ‖p.2.phase t‖) : PhaseGood p := by
  have hnz : ∀ t ∈ Set.Ici (0 : ℝ), p.2.phase t ≠ 0 := by
    intro t ht
    rcases le_or_gt t te with h | h
    · exact hz t ⟨ht, h⟩
    · intro h0
      have := hlow t h.le
      rw [h0, norm_zero] at this
      linarith
  refine ⟨fun t ht => hnz t ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have : p.1.interior = Set.Ioi 0 := by simp only [Leg.interior, hsh]
    rw [this] at ht
    exact ht.le
  · have hq0 := ((hcP 0 le_rfl).tendsto).mono_left (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
    rw [tendsto_nhds_unique hw hq0]
    exact hnz 0 le_rfl
  · have hq1 : Filter.Tendsto p.2.phase (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (p.2.phase 1)) :=
      (hcP.continuousAt (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))).tendsto.mono_left nhdsWithin_le_nhds
    rw [tendsto_nhds_unique hw hq1]
    exact hnz 1 (by norm_num)

theorem lastFP_eq_full {n S : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    {lt : LegTrack n} {p : Leg × SheetLift} (hL : LegLiftOk S f x lt p) (htail : lt.tail = none)
    (hne : d = ClosedFormDifferential.logarithmicPhaseDerivative →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p.2.phase t ≠ 0) :
    (finitePart fun ε : ℝ => ∫ t in (match p.1.shape with
        | .ray => Set.Icc (0 : ℝ) ε⁻¹ | _ => Set.Icc (0 : ℝ) (1 - ε)), f.density x d p.1 p.2 t) =
      ∫ t in p.1.domain, f.density x d p.1 p.2 t := by
  have hshape : p.1.shape ≠ LegShape.ray := by rw [hL.leg]; exact hL.shape htail
  have hdens : (fun t => f.density x d p.1 p.2 t) = legIntegrand p.1 d p.2.value p.2.phase :=
    funext fun t => CurveForm.density_eq_legIntegrand f x d p.1 p.2 t
  have hE := LegTrack.endT_none htail
  have hcV : ContinuousOn p.2.value (Set.Icc 0 1) := by have := hL.contV; rw [hE] at this; simpa using this
  have hcP : ContinuousOn p.2.phase (Set.Icc 0 1) := by have := hL.contP; rw [hE] at this; simpa using this
  have hg : ContinuousOn (fun t => f.density x d p.1 p.2 t) (Set.Icc 0 1) := by
    rw [hdens]
    exact legIntegrand_continuousOn p.1 d hcV hcP hne
  rw [integral_domain_eq_interval p.1 hshape, ← finitePart_truncated hg]
  congr 1
  funext ε
  rcases hs : p.1.shape with _ | _ | _
  · simp only [hs]
  · exact absurd hs hshape
  · simp only [hs]

/-- What the fold feeds the tail check of a chart- or ray-ended leg `lt` at position `k` from the carried
state: the end balls `(g1, g0)` of its tube integral and the tail enclosure. It is the computed data of
`integralStep` for one leg, free of `x`. -/
def lastInput {n : ℕ} (S : ℕ) (st : Settings) (c : IntrinsicSolvedCurveData n) (xs : Fin n → FBall)
    (cs : List Cluster) (pre : ℕ) (d : ClosedFormDifferential) (k : ℕ) (acc : Option (FBall × FBall × FBall))
    (lt : LegTrack n) : Option (FBall × FBall × FBall) :=
  acc.bind fun (_, f1, f0) =>
    if k ≥ pre && !lt.startRegular S xs cs then none else
    (headConsts? S st c.form xs lt d f1 f0).bind fun (h1, h0, _) =>
    (legIntegralEnclosure? S st c.form.poly c.form.secondDerivative xs lt.spec lt.pieces d (h1, h0)).bind
      fun (_, g1, g0) =>
        match lt.tail with
        | none => none
        | some (ch, tail, zr, tauS, cert) =>
          (tailBallAny? S st c.form xs lt.spec ch tail zr tauS cert d g1 g0).map fun B => (g1, g0, B)

/-- `lastInput` of the last leg of a route, reached by folding the legs before it (`x`-free). -/
def tailInput? {n : ℕ} (S : ℕ) (st : Settings) (c : IntrinsicSolvedCurveData n) (xs : Fin n → FBall)
    (cs : List Cluster) (pre : ℕ) (d : ClosedFormDifferential) :
    ℕ → Option (FBall × FBall × FBall) → List (LegTrack n) → Option (FBall × FBall × FBall)
  | _, _, [] => none
  | k, acc, lt :: rest =>
    if rest.isEmpty then lastInput S st c xs cs pre d k acc lt
    else tailInput? S st c xs cs pre d (k + 1) (integralStep S st c xs cs pre d acc (k, lt)) rest

theorem tailInput?_cons {n : ℕ} (S : ℕ) (st : Settings) (c : IntrinsicSolvedCurveData n) (xs : Fin n → FBall)
    (cs : List Cluster) (pre : ℕ) (d : ClosedFormDifferential) (k : ℕ) (acc : Option (FBall × FBall × FBall))
    (lt q : LegTrack n) (r : List (LegTrack n)) :
    tailInput? S st c xs cs pre d k acc (lt :: q :: r) =
      tailInput? S st c xs cs pre d (k + 1) (integralStep S st c xs cs pre d acc (k, lt)) (q :: r) := by
  conv_lhs => rw [tailInput?]
  simp

theorem integralFold_none {n : ℕ} (S : ℕ) (st : Settings) (c : IntrinsicSolvedCurveData n)
    (xs : Fin n → FBall) (cs : List Cluster) (pre : ℕ) (d : ClosedFormDifferential)
    (L : List (ℕ × LegTrack n)) : L.foldl (integralStep S st c xs cs pre d) none = none := by
  induction L with
  | nil => rfl
  | cons a l ih => simpa [List.foldl_cons, integralStep] using ih

/-- One leg of the fold: the head constants and the head ball (`headConsts?`: the start `F'(t₀)`, `F(t₀)` and the
finite part of the head), then the tube integral from `(g1, g0)`. Soundness: the head ball plus the tube ball
contains the integral of the leg over `[0, endT]`, the end balls contain the end values, and (for `dF / F`) the phase
has no zero on `[0, endT]`. One lemma for a regular start (the head ball is `0`) and an integrable start. -/
theorem legStep_sound {n S : ℕ} (hS : 0 < S) (c : IntrinsicSolvedCurveData n) (st : Settings)
    (b : CertifiedParameters n) {x : Fin n → ℝ} (hx : b.Mem x) {lt : LegTrack n} {p : Leg × SheetLift}
    (hL : LegLiftOk S c.form x lt p) (hT : TailOk S c.form x (b.toBalls S) lt p) (d : ClosedFormDifferential)
    {f1 f0 g1 g0 Bh I k1 k0 : FBall} (hf1 : f1.Contains S (p.2.value 0)) (hf0 : f0.Contains S (p.2.phase 0))
    (hh : headConsts? S st c.form (b.toBalls S) lt d f1 f0 = some (g1, g0, Bh))
    (hleg : legIntegral2? S st c.form.poly c.form.secondDerivative (b.toBalls S) lt.spec lt.pieces d (g1, g0) =
      some (I, k1, k0)) :
    (FBall.add Bh I).Contains S (∫ t in (0 : ℝ)..(lt.endT : ℝ), legIntegrand (lt.spec.at x) d p.2.value p.2.phase t) ∧
    k1.Contains S (p.2.value lt.endT) ∧ k0.Contains S (p.2.phase lt.endT) ∧
    (d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), p.2.phase t ≠ 0) := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨pl, s⟩ := p
  have hleg0 : pl = lt.spec.at x := hL.leg
  subst hleg0
  have hadm := hL.adm
  rcases lt.head_cases with hh0 | ⟨ch, hd, zr, tauS, cert, hh0⟩
  · -- a regular start
    have hstart : lt.startT = 0 := LegTrack.startT_none hh0
    rw [headConsts?_none S st c.form (b.toBalls S) hh0 d f1 f0] at hh
    obtain ⟨rfl, rfl, rfl⟩ : f1 = g1 ∧ f0 = g0 ∧ FBall.zero = Bh := by simpa using hh
    obtain ⟨hI, hg1, hg0, hne⟩ := legIntegral2?_sound hS hxs hL.chain.1 hL.facts hleg
      (by rw [hstart]; simpa using hf1) (by rw [hstart]; simpa using hf0)
    rw [hL.chain.2] at hI hg1 hg0
    rw [hstart] at hI
    simp only [Rat.cast_zero] at hI
    refine ⟨by simpa using FBall.add_sound (FBall.zero_sound S) hI, hg1, hg0, fun hlog t ht => ?_⟩
    obtain ⟨pc, hpc, hpt⟩ := hL.cover t (by rw [hstart]; simpa using ht)
    exact hne hlog pc hpc t hpt
  · -- an integrable start
    obtain ⟨htd, h0p, h01p, h1p, hkrh, hq, hdisc⟩ := hT.2 ch hd zr tauS cert hh0
    have hstart : lt.startT = hd.t₀ := LegTrack.startT_some hh0
    have hlt := hL.startT_lt
    rw [hstart] at hlt
    have hlt' : (hd.t₀ : ℝ) ≤ lt.endT := by exact_mod_cast hlt.le
    have hcv : ContinuousOn s.value (Set.Icc 0 (hd.t₀ : ℝ)) := hL.contV.mono (Set.Icc_subset_Icc_right hlt')
    have hcp : ContinuousOn s.phase (Set.Icc 0 (hd.t₀ : ℝ)) := hL.contP.mono (Set.Icc_subset_Icc_right hlt')
    obtain ⟨hg1, hg0, hBh, hnh⟩ := headConsts?_sound hS c.form st b hx lt hh0 htd h01p h0p h1p hkrh hq hadm hdisc
      hcv hcp d hf1 hf0 hh
    obtain ⟨hI, hk1, hk0, hne⟩ := legIntegral2?_sound hS hxs hL.chain.1 hL.facts hleg
      (by rw [hstart]; exact hg1) (by rw [hstart]; exact hg0)
    rw [hL.chain.2] at hI hk1 hk0
    rw [hstart] at hI
    have hnz : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ),
        s.phase t ≠ 0 := by
      intro hlog t ht
      rcases le_total t (hd.t₀ : ℝ) with h | h
      · exact hnh hlog t ⟨ht.1, h⟩
      · obtain ⟨pc, hpc, hpt⟩ := hL.cover t (by rw [hstart]; exact ⟨h, ht.2⟩)
        exact hne hlog pc hpc t hpt
    have hcont : ContinuousOn (legIntegrand (lt.spec.at x) d s.value s.phase) (Set.Icc 0 (lt.endT : ℝ)) :=
      legIntegrand_continuousOn (lt.spec.at x) d hL.contV hL.contP hnz
    have h0t : (0 : ℝ) ≤ hd.t₀ := h0p.le
    have hi1 : IntervalIntegrable (legIntegrand (lt.spec.at x) d s.value s.phase) volume 0 (hd.t₀ : ℝ) :=
      (hcont.mono (by rw [Set.uIcc_of_le h0t]; exact Set.Icc_subset_Icc_right hlt')).intervalIntegrable
    have hi2 : IntervalIntegrable (legIntegrand (lt.spec.at x) d s.value s.phase) volume (hd.t₀ : ℝ) lt.endT :=
      (hcont.mono (by rw [Set.uIcc_of_le hlt']; exact fun t ht => ⟨le_trans h0t ht.1, ht.2⟩)).intervalIntegrable
    refine ⟨?_, hk1, hk0, hnz⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    exact FBall.add_sound hBh hI

set_option maxHeartbeats 1600000 in
theorem integralFold_sound {n S : ℕ} (hS : 0 < S) (c : IntrinsicSolvedCurveData n) (st : Settings)
    (b : CertifiedParameters n) {x : Fin n → ℝ} (hx : b.Mem x) (cs : List Cluster)
    (pre : ℕ) (d : ClosedFormDifferential) {out : FBall × FBall × FBall} :
    ∀ {tr : List (LegTrack n)} {ps : List (Leg × SheetLift)},
      List.Forall₂ (LegLiftOk S c.form x) tr ps →
      List.Forall₂ (TailOk S c.form x (b.toBalls S)) tr ps → TailsLast tr →
      ∀ (k : ℕ) (tot f1 f0 : FBall) (v : ℂ), RouteChain ps →
        (∀ p ∈ ps.head?, f1.Contains S (p.2.value 0) ∧ f0.Contains S (p.2.phase 0)) →
        tot.Contains S v →
        ((List.range' k tr.length).zip tr).foldl (integralStep S st c (b.toBalls S) cs pre d)
          (some (tot, f1, f0)) = some out →
        out.1.Contains S (v + sumFromFP c.form x d pre k ps) ∧
        (d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ p ∈ ps, PhaseGood p) ∧
        (∀ lt₀ ∈ tr, ∀ ch tail zr tauS cert, lt₀.tail = some (ch, tail, zr, tauS, cert) →
          ∃ g1 g0 B, tailInput? S st c (b.toBalls S) cs pre d k (some (tot, f1, f0)) tr = some (g1, g0, B) ∧
            tailBallAny? S st c.form (b.toBalls S) lt₀.spec ch tail zr tauS cert d g1 g0 = some B ∧
            ∃ p, ps.getLast? = some p ∧ g1.Contains S (p.2.value tail.t₁) ∧ g0.Contains S (p.2.phase tail.t₁))
  | _, _, List.Forall₂.nil, _, _, k, tot, f1, f0, v, _, _, htot, h => by
    simp only [List.length_nil, List.range'_zero, List.zip_nil_left, List.foldl_nil,
      Option.some.injEq] at h
    subst h
    exact ⟨by simpa [sumFromFP] using htot, fun _ p hp => by simp at hp, fun lt₀ hlt₀ => by simp at hlt₀⟩
  | _, _, @List.Forall₂.cons _ _ _ lt p tr' ps' hL hrest, hT, hTL, k, tot, f1, f0, v, hch, hhead, htot, h => by
    have hxs := CertifiedParameters.toBalls_contains hS hx
    cases hT with
    | cons hTok hTrest =>
    have hTL' : TailsLast tr' := by
      cases tr' with
      | nil => trivial
      | cons q r => exact hTL.2
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldl_cons] at h
    rcases hs : integralStep S st c (b.toBalls S) cs pre d (some (tot, f1, f0)) (k, lt) with
      _ | ⟨tot', g1', g0'⟩
    · rw [hs, integralFold_none] at h
      exact absurd h (by simp)
    · rw [hs] at h
      have hs0 := hs
      unfold integralStep at hs
      obtain ⟨⟨tot2, f12, f02⟩, hacc, hs'⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨rfl, rfl, rfl⟩ : tot = tot2 ∧ f1 = f12 ∧ f0 = f02 := by simpa using hacc
      dsimp only at hs'
      by_cases hg : (k ≥ pre && !lt.startRegular S (b.toBalls S) cs) = true
      · rw [if_pos hg] at hs'
        exact absurd hs' (by simp)
      · rw [if_neg hg] at hs'
        obtain ⟨⟨h1', h0', Bh⟩, hhc, hs'⟩ := Option.bind_eq_some_iff.1 hs'
        obtain ⟨⟨I, g1, g0⟩, hleg, hs2⟩ := Option.bind_eq_some_iff.1 hs'
        have hleg' : legIntegral2? S st c.form.poly c.form.secondDerivative (b.toBalls S) lt.spec lt.pieces d
            (h1', h0') = some (I, g1, g0) := hleg
        obtain ⟨hf1, hf0⟩ := hhead p (by simp)
        obtain ⟨hI, hg1, hg0, hnz⟩ := legStep_sound hS c st b hx hL hTok d hf1 hf0 hhc hleg'
        have hdens : ∀ t, c.form.density x d p.1 p.2 t =
            legIntegrand (lt.spec.at x) d p.2.value p.2.phase t := by
          intro t; simp only [CurveForm.density_eq_legIntegrand, hL.leg]
        have hmain : ∃ w : ℂ, tot'.Contains S (v + (if pre ≤ k then w else 0)) ∧
            (ps' = [] → w = legFP c.form x d p) ∧
            (ps' ≠ [] → w = ∫ t in p.1.domain, c.form.density x d p.1 p.2 t) ∧
            (ps' ≠ [] → g1'.Contains S (p.2.value 1) ∧ g0'.Contains S (p.2.phase 1)) ∧
            (d = ClosedFormDifferential.logarithmicPhaseDerivative → PhaseGood p) ∧
            (∀ ch tail zr tauS cert, lt.tail = some (ch, tail, zr, tauS, cert) →
              ∃ g1 g0 B, lastInput S st c (b.toBalls S) cs pre d k (some (tot, f1, f0)) lt = some (g1, g0, B) ∧
                tailBallAny? S st c.form (b.toBalls S) lt.spec ch tail zr tauS cert d g1 g0 = some B ∧
                g1.Contains S (p.2.value tail.t₁) ∧ g0.Contains S (p.2.phase tail.t₁)) := by
          rcases htl : lt.tail with _ | ⟨ch, tail, zr, tauS, cert⟩
          · -- a chartless leg
            rw [htl] at hs2
            dsimp only at hs2
            obtain ⟨h1, h23⟩ := Prod.mk.inj (Option.some.inj hs2)
            obtain ⟨h2, h3⟩ := Prod.mk.inj h23
            subst h2
            subst h3
            simp only [ge_iff_le] at h1
            have hE := LegTrack.endT_none htl
            have hshape : p.1.shape ≠ LegShape.ray := by rw [hL.leg]; exact hL.shape htl
            rw [hE] at hI hg1 hg0
            simp only [Rat.cast_zero, Rat.cast_one] at hI hg1 hg0
            have hfull : (∫ t in p.1.domain, c.form.density x d p.1 p.2 t) =
                ∫ t in (0 : ℝ)..1, legIntegrand (lt.spec.at x) d p.2.value p.2.phase t := by
              rw [integral_domain_eq_interval p.1 hshape]
              simp only [hdens]
            have hz : d = ClosedFormDifferential.logarithmicPhaseDerivative →
                ∀ t ∈ Set.Icc (0 : ℝ) 1, p.2.phase t ≠ 0 := fun hd t ht =>
              hnz hd t (by rw [hE]; simpa using ht)
            have hcP : ContinuousOn p.2.phase (Set.Icc 0 1) := by
              have := hL.contP
              rw [hE] at this
              simpa using this
            refine ⟨∫ t in p.1.domain, c.form.density x d p.1 p.2 t, ?_, fun hnil => ?_, fun _ => rfl,
              fun _ => ⟨hg1, hg0⟩, fun hd => phaseGood_of hshape (hz hd) hcP,
              fun _ _ _ _ _ h => absurd h (by simp)⟩
            · rw [← h1]
              by_cases hk : pre ≤ k
              · rw [if_pos hk, if_pos hk]
                rw [← hfull] at hI
                exact FBall.add_sound htot hI
              · rw [if_neg hk, if_neg hk, add_zero]
                exact htot
            · unfold legFP
              exact (lastFP_eq_full c.form x d hL htl (fun hd => hz hd)).symm
          · -- the chart-ended last leg (a chord end or a ray end)
            rw [htl] at hs2
            obtain ⟨B, hB, hs3⟩ := Option.map_eq_some_iff.1 hs2
            dsimp only at hs3
            obtain ⟨h1, h23⟩ := Prod.mk.inj hs3
            obtain ⟨h2, h3⟩ := Prod.mk.inj h23
            subst h2
            subst h3
            have hE := LegTrack.endT_some htl
            have hnil : ps' = [] := by
              cases hrest with
              | nil => rfl
              | cons _ _ =>
                exfalso
                have h0 : lt.tail = none := hTL.1
                rw [htl] at h0
                exact absurd h0 (by simp)
            subst hnil
            have hpos : 0 < ch.e := tailBallAny?_e_pos hB
            have hte0 : (0 : ℝ) < tail.t₁ := by
              have := hL.endT_pos
              rw [hE] at this
              exact_mod_cast this
            have hcP : ContinuousOn p.2.phase (Set.Icc 0 (tail.t₁ : ℝ)) := by
              have := hL.contP
              rw [hE] at this
              exact this
            have hzt : d = ClosedFormDifferential.logarithmicPhaseDerivative →
                ∀ t ∈ Set.Icc (0 : ℝ) (tail.t₁ : ℝ), p.2.phase t ≠ 0 := fun hd t ht =>
              hnz hd t (by rw [hE]; exact ht)
            rw [hE] at hI hg1 hg0
            have hTailC : ∀ ch' tail' zr' tauS' cert', some (ch, tail, zr, tauS, cert) = some (ch', tail', zr', tauS', cert') →
                ∃ g1' g0' B', lastInput S st c (b.toBalls S) cs pre d k (some (tot, f1, f0)) lt =
                    some (g1', g0', B') ∧
                  tailBallAny? S st c.form (b.toBalls S) lt.spec ch' tail' zr' tauS' cert' d g1' g0' = some B' ∧
                  g1'.Contains S (p.2.value tail'.t₁) ∧ g0'.Contains S (p.2.phase tail'.t₁) := by
              intro ch' tail' zr' tauS' cert' h'
              simp only [Option.some.injEq, Prod.mk.injEq] at h'
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
              refine ⟨g1, g0, B, ?_, hB, hg1, hg0⟩
              simp [lastInput, hg, hhc, hleg, htl, hB]
            by_cases hr : lt.spec.shape = LegShape.ray
            · -- a ray end
              rw [tailBallAny?_ray hr] at hB
              obtain ⟨tailI, J, hh, hJ, hBJ⟩ := tailBallRay?_eq hB
              obtain ⟨tailI', hh', htd, htube, yg, hpyg, ctx⟩ := (hTok.1 ch tail zr tauS cert htl).2 hr
              obtain rfl : tailI = tailI' := Option.some.inj (hh.symm.trans hh')
              have hf1' : g1.Contains S ((liftOf c.form x (lt.spec.at x) yg (p.2.value 0) (p.2.phase 0)).value
                  (tail.t₁ : ℝ)) := by rw [← hpyg]; exact hg1
              have hf0' : g0.Contains S ((liftOf c.form x (lt.spec.at x) yg (p.2.value 0) (p.2.phase 0)).phase
                  (tail.t₁ : ℝ)) := by rw [← hpyg]; exact hg0
              obtain ⟨⟨P, r, L, hFP, hBL⟩, hm⟩ := tailBallRay?_sound hS c.form st b cert hx lt.spec tail tailI zr
                tauS ch hh htd htube (p.2.value 0) (p.2.phase 0) ctx d hJ hBJ hf1' hf0'
              have hray' : (lt.spec.at x).shape = LegShape.ray := hr
              have hspan : (lt.spec.at x).span = Set.Ici 0 := Leg.span_of_ray hray'
              obtain ⟨hv, hph⟩ := lift_continuous_span c.form x (lt.spec.at x) (p.2.value 0) (p.2.phase 0)
                (by rw [hspan]; exact ctx.hyc) (by rw [hspan]; exact ctx.hden)
              have hvp : ContinuousOn p.2.value (Set.Ici 0) := by rw [hpyg, ← hspan]; exact hv
              have hpp : ContinuousOn p.2.phase (Set.Ici 0) := by rw [hpyg, ← hspan]; exact hph
              have hnz : d = ClosedFormDifferential.logarithmicPhaseDerivative →
                  ∀ t ∈ Set.Ici (0 : ℝ), p.2.phase t ≠ 0 := fun hd t ht => by
                rcases le_or_gt t (tail.t₁ : ℝ) with h | h
                · exact hzt hd t ⟨ht, h⟩
                · obtain ⟨m, hm0, hlow⟩ := hm hd
                  intro h0
                  have := hlow t h.le
                  rw [← hpyg, h0, norm_zero] at this
                  linarith
              have hPG : d = ClosedFormDifferential.logarithmicPhaseDerivative → PhaseGood p := fun hd => by
                obtain ⟨m, hm0, hlow⟩ := hm hd
                refine phaseGood_ray (by rw [hL.leg]; exact hr) hte0 hm0 hpp (hzt hd) ?_
                intro t ht
                have := hlow t ht
                rw [← hpyg] at this
                exact this
              have hcont : ContinuousOn (fun t => c.form.density x d p.1 p.2 t) (Set.Ici 0) := by
                have : (fun t => c.form.density x d p.1 p.2 t) = legIntegrand p.1 d p.2.value p.2.phase :=
                  funext fun t => CurveForm.density_eq_legIntegrand c.form x d p.1 p.2 t
                rw [this]
                exact legIntegrand_continuousOn p.1 d hvp hpp hnz
              rw [← hpyg, ← hL.leg] at hFP
              have hFPL := lastFP_ray c.form x d p hte0 (by rw [hL.leg]; exact hr) hcont hpos hFP
              have hI' : (FBall.add Bh I).Contains S (∫ t in (0 : ℝ)..(tail.t₁ : ℝ), c.form.density x d p.1 p.2 t) := by
                simp only [hdens]
                exact hI
              refine ⟨legFP c.form x d p, ?_, fun _ => rfl, fun hne' => absurd rfl hne',
                fun hne' => absurd rfl hne', hPG, hTailC⟩
              rw [← h1]
              by_cases hk : pre ≤ k
              · rw [if_pos hk, if_pos hk, hFPL, add_comm L, ← add_assoc]
                exact FBall.add_sound (FBall.add_sound htot hI') hBL
              · rw [if_neg hk, if_neg hk, add_zero]
                exact htot
            · -- a chord end
              rw [tailBallAny?_chord hr] at hB
              have hshape : p.1.shape ≠ LegShape.ray := by rw [hL.leg]; exact hr
              obtain ⟨htd, htube, hw, hvp, hpp, -⟩ := (hTok.1 ch tail zr tauS cert htl).1 hr
              obtain ⟨⟨P, r, L, hFP, hBL⟩, hm⟩ := tailBall?_sound_win hS c.form st b cert hx lt.spec tail zr tauS ch
                htd htube hw d hB hg1 hg0
              have hte1 := hw.ht1
              have hPG : d = ClosedFormDifferential.logarithmicPhaseDerivative → PhaseGood p := fun hd => by
                obtain ⟨m, hm0, hlow⟩ := hm hd
                exact phaseGood_chart hshape hte0 hte1 hm0 hcP (hzt hd) hlow
              have hcont : ContinuousOn (fun t => c.form.density x d p.1 p.2 t) (Set.Ico 0 1) := by
                have : (fun t => c.form.density x d p.1 p.2 t) = legIntegrand p.1 d p.2.value p.2.phase :=
                  funext fun t => CurveForm.density_eq_legIntegrand c.form x d p.1 p.2 t
                rw [this]
                refine legIntegrand_continuousOn p.1 d hvp hpp (fun hd t ht => ?_)
                rcases eq_or_lt_of_le ht.1 with h0 | h0
                · rw [← h0]; exact hzt hd 0 ⟨le_rfl, hte0.le⟩
                · exact (hPG hd).1 t (by rw [Leg.interior_of_ne_ray hshape]; exact ⟨h0, ht.2⟩)
              rw [← hL.leg] at hFP
              have hFPL := lastFP_chart c.form x d p hte0 hte1 hshape hcont hpos hFP
              have hI' : (FBall.add Bh I).Contains S (∫ t in (0 : ℝ)..(tail.t₁ : ℝ), c.form.density x d p.1 p.2 t) := by
                simp only [hdens]
                exact hI
              refine ⟨legFP c.form x d p, ?_, fun _ => rfl, fun hne' => absurd rfl hne',
                fun hne' => absurd rfl hne', hPG, hTailC⟩
              rw [← h1]
              by_cases hk : pre ≤ k
              · rw [if_pos hk, if_pos hk, hFPL, ← add_assoc]
                exact FBall.add_sound (FBall.add_sound htot hI') hBL
              · rw [if_neg hk, if_neg hk, add_zero]
                exact htot
        obtain ⟨w, htot', hw1, hw2, hhd, hPG, hTC⟩ := hmain
        have hchR : RouteChain ps' := by
          cases ps' with
          | nil => trivial
          | cons q r => exact hch.2
        have hheadR : ∀ q ∈ ps'.head?, g1'.Contains S (q.2.value 0) ∧ g0'.Contains S (q.2.phase 0) := by
          cases ps' with
          | nil => intro q hq; simp at hq
          | cons q r =>
            intro q' hq'
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq'
            subst hq'
            obtain ⟨⟨-, hv, hp'⟩, -⟩ := hch
            rw [← hv, ← hp']
            exact hhd (by simp)
        obtain ⟨hres, hlog, hTR⟩ := integralFold_sound hS c st b hx cs pre d hrest hTrest hTL' (k + 1) tot' g1' g0'
          (v + (if pre ≤ k then w else 0)) hchR hheadR htot' h
        refine ⟨?_, ?_, ?_⟩
        · rw [sumFromFP_cons c.form x d pre k p ps' w hw1 hw2, ← add_assoc]
          exact hres
        · intro hd q hq
          rcases List.mem_cons.1 hq with rfl | hq'
          · exact hPG hd
          · exact hlog hd q hq'
        · intro lt₀ hlt₀ ch' tail' zr' tauS' cert' h0
          rcases List.mem_cons.1 hlt₀ with rfl | hm
          · -- the tail leg is the last one
            have hnil : tr' = [] := by
              cases tr' with
              | nil => rfl
              | cons q r => rw [hTL.1] at h0; exact absurd h0 (by simp)
            subst hnil
            have hpn : ps' = [] := by cases hrest; rfl
            subst hpn
            obtain ⟨g1, g0, B, hin, hchk, hc1, hc0⟩ := hTC ch' tail' zr' tauS' cert' h0
            refine ⟨g1, g0, B, ?_, hchk, p, rfl, hc1, hc0⟩
            simpa [tailInput?] using hin
          · -- the tail leg is later
            obtain ⟨g1, g0, B, hin, hchk, p', hp', hc1, hc0⟩ := hTR lt₀ hm ch' tail' zr' tauS' cert' h0
            have hne : tr' ≠ [] := List.ne_nil_of_mem hm
            have hne' : ps' ≠ [] := by
              intro hpn; subst hpn; cases hrest; exact hne rfl
            refine ⟨g1, g0, B, ?_, hchk, p', ?_, hc1, hc0⟩
            · obtain ⟨q, r, rfl⟩ := List.exists_cons_of_ne_nil hne
              rw [tailInput?_cons, hs0]
              exact hin
            · obtain ⟨q, r, rfl⟩ := List.exists_cons_of_ne_nil hne'
              simpa using hp'


theorem integralList_eq_sum {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) :
    ∀ (L : List (Leg × SheetLift)),
      (∀ p ∈ L, (finitePart fun ε : ℝ => ∫ t in (match p.1.shape with
        | .ray => Set.Icc (0 : ℝ) ε⁻¹ | _ => Set.Icc (0 : ℝ) (1 - ε)), f.density x d p.1 p.2 t) =
          ∫ t in p.1.domain, f.density x d p.1 p.2 t) →
      integralList f x d L = (L.map fun p => ∫ t in p.1.domain, f.density x d p.1 p.2 t).sum
  | [], _ => by simp [integralList]
  | [p], h => by simpa [integralList] using h p (by simp)
  | p :: q :: r, h => by
    simp only [integralList, List.map_cons, List.sum_cons]
    rw [integralList_eq_sum f x d (q :: r) (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))]
    simp only [List.map_cons, List.sum_cons]

theorem sumFrom_eq {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) (pre : ℕ) :
    ∀ (ps : List (Leg × SheetLift)) (k : ℕ), sumFrom f x d pre k ps =
      ((ps.drop (pre - k)).map fun p => ∫ t in p.1.domain, f.density x d p.1 p.2 t).sum
  | [], k => by simp [sumFrom]
  | p :: r, k => by
    rcases Nat.lt_or_ge k pre with hk | hk
    · have e : pre - k = (pre - (k + 1)) + 1 := by omega
      rw [e, List.drop_succ_cons, ← sumFrom_eq f x d pre r (k + 1)]
      have hk' : ¬ pre ≤ k := Nat.not_le.2 hk
      simp [sumFrom, hk']
    · have hk' : pre ≤ k := hk
      have h0 : pre - k = 0 := by omega
      have h1 : pre - (k + 1) = 0 := by omega
      rw [h0, List.drop_zero]
      simp only [sumFrom, if_pos hk', List.map_cons, List.sum_cons]
      rw [sumFrom_eq f x d pre r (k + 1), h1, List.drop_zero]

/-! ### Start regularity of a tracked route (input of `Realisation.integral_eq_list`)

`Realisation.integral` cuts the START of the first scored leg as it cuts the END of the last
(`Period.lean`). At a regular start (the density integrable up to the first leg's start) it equals the plain
end-cut integral (`Realisation.integral_eq_plain`); the lemmas below prove that regularity from the check, for
every tracked route (the tracker starts every leg at `t = 0` with a regular lift). -/

/-- No zero of the phase on the closed chord leg, from `PhaseGood` and continuity. -/
theorem PhaseGood.icc {p : Leg × SheetLift} (hg : PhaseGood p) (hsh : p.1.shape ≠ LegShape.ray)
    (hc : ContinuousOn p.2.phase (Set.Icc 0 1)) : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.2.phase t ≠ 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]
    have hI2 : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self
    exact hg.2.1 _ (((hc 0 ⟨le_rfl, zero_le_one⟩).tendsto).mono_left (nhdsWithin_le_iff.2 hI2))
  · rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]
      have hI2 : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Icc_self
      exact hg.2.2 _ (((hc 1 ⟨zero_le_one, le_rfl⟩).tendsto).mono_left (nhdsWithin_le_iff.2 hI2))
    · exact hg.1 t (by rw [Leg.interior_of_ne_ray hsh]; exact ⟨h0, h1⟩)

/-- No zero of the phase on the span of the leg (chord `[0, 1)`, ray `[0, ∞)`), from `PhaseGood` and continuity
on the span. -/
theorem PhaseGood.span {p : Leg × SheetLift} (hg : PhaseGood p)
    (hc : ContinuousOn p.2.phase p.1.span) : ∀ t ∈ p.1.span, p.2.phase t ≠ 0 := by
  intro t ht
  rcases eq_or_lt_of_le (Leg.span_nonneg ht) with h0 | h0
  · rw [← h0]
    have hI2 : p.1.span ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.mem_of_superset p.1.eventually_interior (fun u hu => p.1.interior_subset_span hu)
    exact hg.2.1 _ (((hc 0 p.1.zero_mem_span).tendsto).mono_left (nhdsWithin_le_iff.2 hI2))
  · apply hg.1 t
    by_cases hr : p.1.shape = LegShape.ray
    · have : p.1.interior = Set.Ioi 0 := by simp only [Leg.interior, hr]
      rw [this]; exact h0
    · rw [Leg.interior_of_ne_ray hr]
      rw [Leg.span_of_ne_ray hr] at ht
      exact ⟨h0, ht.2⟩

theorem Leg.Icc_subset_span_of_lt (l : Leg) {s : ℝ} (h : s < 1) : Set.Icc 0 s ⊆ l.span := by
  by_cases hr : l.shape = LegShape.ray
  · rw [Leg.span_of_ray hr]; exact fun u hu => hu.1
  · rw [Leg.span_of_ne_ray hr]; exact fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 h⟩

/-- A density continuous on the span of its leg is integrable near the start and on the end cuts. -/
theorem startReg_of_cont {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    (p : Leg × SheetLift) (hcont : ContinuousOn (fun t => f.density x d p.1 p.2 t) p.1.span) :
    (∃ b₀ : ℝ, 0 < b₀ ∧ IntegrableOn (fun t => f.density x d p.1 p.2 t) (Set.Icc 0 b₀)) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IntegrableOn (fun t => f.density x d p.1 p.2 t) (p.1.endCut ε)) := by
  refine ⟨⟨1 / 2, by norm_num,
    (hcont.mono (p.1.Icc_subset_span_of_lt (by norm_num))).integrableOn_Icc⟩, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  by_cases hr : p.1.shape = LegShape.ray
  · have : p.1.endCut ε = Set.Icc 0 ε⁻¹ := by simp only [Leg.endCut, hr]
    rw [this]
    exact (hcont.mono (by rw [Leg.span_of_ray hr]; exact fun u hu => hu.1)).integrableOn_Icc
  · rw [Leg.endCut_eq_Icc hr]
    exact (hcont.mono (p.1.Icc_subset_span_of_lt (by linarith [hε.1]))).integrableOn_Icc

theorem LegLiftOk.startReg {n S : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    {xs : Fin n → FBall} {lt : LegTrack n} {p : Leg × SheetLift} (hL : LegLiftOk S f x lt p)
    (hT : TailOk S f x xs lt p)
    (hPG : d = ClosedFormDifferential.logarithmicPhaseDerivative → PhaseGood p) :
    (∃ b₀ : ℝ, 0 < b₀ ∧ IntegrableOn (fun t => f.density x d p.1 p.2 t) (Set.Icc 0 b₀)) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IntegrableOn (fun t => f.density x d p.1 p.2 t) (p.1.endCut ε)) ∧
      (lt.tail = none → IntegrableOn (fun t => f.density x d p.1 p.2 t) p.1.domain) := by
  have hdens : (fun t => f.density x d p.1 p.2 t) = legIntegrand p.1 d p.2.value p.2.phase :=
    funext fun t => CurveForm.density_eq_legIntegrand f x d p.1 p.2 t
  rcases htl : lt.tail with _ | ⟨ch, tail, zr, tauS, cert⟩
  · have hshape : p.1.shape ≠ LegShape.ray := by rw [hL.leg]; exact hL.shape htl
    have hE := LegTrack.endT_none htl
    have hcV : ContinuousOn p.2.value (Set.Icc 0 1) := by
      have := hL.contV; rw [hE] at this; simpa using this
    have hcP : ContinuousOn p.2.phase (Set.Icc 0 1) := by
      have := hL.contP; rw [hE] at this; simpa using this
    have hg : ContinuousOn (fun t => f.density x d p.1 p.2 t) (Set.Icc 0 1) := by
      rw [hdens]
      exact legIntegrand_continuousOn p.1 d hcV hcP (fun hd => (hPG hd).icc hshape hcP)
    have hsp : ContinuousOn (fun t => f.density x d p.1 p.2 t) p.1.span := by
      rw [Leg.span_of_ne_ray hshape]; exact hg.mono Set.Ico_subset_Icc_self
    obtain ⟨h1, h2⟩ := startReg_of_cont f x d p hsp
    exact ⟨h1, h2, fun _ => by rw [Leg.domain_eq_Icc hshape]; exact hg.integrableOn_Icc⟩
  · by_cases hr : lt.spec.shape = LegShape.ray
    · obtain ⟨tailI', hh', htd, htube, yg, hpyg, ctx⟩ := (hT.1 ch tail zr tauS cert htl).2 hr
      have hray' : (lt.spec.at x).shape = LegShape.ray := hr
      have hspan : (lt.spec.at x).span = Set.Ici 0 := Leg.span_of_ray hray'
      obtain ⟨hv, hph⟩ := lift_continuous_span f x (lt.spec.at x) (p.2.value 0) (p.2.phase 0)
        (by rw [hspan]; exact ctx.hyc) (by rw [hspan]; exact ctx.hden)
      have hps : p.1.span = Set.Ici 0 := by rw [hL.leg]; exact hspan
      have hvp : ContinuousOn p.2.value p.1.span := by rw [hps, hpyg, ← hspan]; exact hv
      have hpp : ContinuousOn p.2.phase p.1.span := by rw [hps, hpyg, ← hspan]; exact hph
      have hcont : ContinuousOn (fun t => f.density x d p.1 p.2 t) p.1.span := by
        rw [hdens]
        exact legIntegrand_continuousOn p.1 d hvp hpp (fun hd => (hPG hd).span hpp)
      obtain ⟨h1, h2⟩ := startReg_of_cont f x d p hcont
      exact ⟨h1, h2, fun h => absurd h (by simp)⟩
    · obtain ⟨-, -, -, hv, hph, -⟩ := (hT.1 ch tail zr tauS cert htl).1 hr
      have hshape : p.1.shape ≠ LegShape.ray := by rw [hL.leg]; exact hr
      have hps : p.1.span = Set.Ico 0 1 := Leg.span_of_ne_ray hshape
      have hvp : ContinuousOn p.2.value p.1.span := by rw [hps]; exact hv
      have hpp : ContinuousOn p.2.phase p.1.span := by rw [hps]; exact hph
      have hcont : ContinuousOn (fun t => f.density x d p.1 p.2 t) p.1.span := by
        rw [hdens]
        exact legIntegrand_continuousOn p.1 d hvp hpp (fun hd => (hPG hd).span hpp)
      obtain ⟨h1, h2⟩ := startReg_of_cont f x d p hcont
      exact ⟨h1, h2, fun h => absurd h (by simp)⟩

theorem tailsLast_tail {n : ℕ} {lt : LegTrack n} {tr : List (LegTrack n)} (h : TailsLast (lt :: tr)) :
    TailsLast tr := by
  cases tr with
  | nil => trivial
  | cons q r => exact h.2

theorem route_head_aux {n S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {xs : Fin n → FBall} :
    ∀ {tr : List (LegTrack n)} {ps : List (Leg × SheetLift)},
      List.Forall₂ (LegLiftOk S f x) tr ps → List.Forall₂ (TailOk S f x xs) tr ps → TailsLast tr →
      ∀ (pre : ℕ) (p : Leg × SheetLift), (ps.drop pre).head? = some p →
        ∃ lt ∈ tr, LegLiftOk S f x lt p ∧ TailOk S f x xs lt p ∧
          (2 ≤ (ps.drop pre).length → lt.tail = none) ∧ p ∈ ps
  | _, _, List.Forall₂.nil, _, _, pre, p, hp => by simp at hp
  | _, _, List.Forall₂.cons (a := lt) (b := q) hL hr, hT, hTL, pre, p, hp => by
    cases hT with
    | cons hT0 hTr =>
      cases pre with
      | zero =>
        simp only [List.drop_zero, List.head?_cons, Option.some.injEq] at hp
        subst hp
        refine ⟨lt, List.mem_cons_self .., hL, hT0, fun h2 => ?_, List.mem_cons_self ..⟩
        cases hr with
        | nil => simp at h2
        | cons _ _ => exact hTL.1
      | succ pre' =>
        simp only [List.drop_succ_cons] at hp
        obtain ⟨lt', hlt', hL', hT', h2, hm⟩ := route_head_aux hr hTr (tailsLast_tail hTL) pre' p hp
        exact ⟨lt', List.mem_cons_of_mem _ hlt', hL', hT', by simpa using h2, List.mem_cons_of_mem _ hm⟩

/-- Every tracked route starts regularly: `Realisation.StartRegular`, PROVED from the computed check (the
`LegLiftOk`/`TailOk` package and, for `dF / F`, `PhaseGood`), never assumed. -/
theorem startRegular_of_route {n S : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    {xs : Fin n → FBall} {tr : List (LegTrack n)} {ps : List (Leg × SheetLift)}
    (hF : List.Forall₂ (LegLiftOk S f x) tr ps) (hT : List.Forall₂ (TailOk S f x xs) tr ps)
    (hTL : TailsLast tr)
    (hPG : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ q ∈ ps, PhaseGood q) (pre : ℕ) :
    (⟨ps, pre⟩ : Realisation).StartRegular f x d := by
  intro p hp
  obtain ⟨lt, -, hL, hT', h2, hm⟩ := route_head_aux hF hT hTL pre p hp
  obtain ⟨hb, hev, hfull⟩ := hL.startReg f x d hT' (fun hd => hPG hd p hm)
  exact ⟨hb, hev, fun h => hfull (h2 h)⟩

/-- T30: the tracked integral encloses the realisation integral. A chart-ended last leg enters by the tube
integral on `[0, t₁]` plus the finite part of its tail (`tailBall?`). -/
theorem trackIntegralLink {n : ℕ} (st : Settings) (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) {x : Fin n → ℝ} (hx : b.Mem x) : TrackIntegralLink st c b x := by
  intro cls d tr I0 htr hI
  have hS := scaleOf_pos st.bits
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨ps, hF, hchain, hstart, hR, hsimple, hsel, ys, -, -, -, -, -, -, hT, hTL⟩ :=
    c.trackRealisation_realises st b cls htr hx
  have hR' : c.IsRealisation x (LegChoice.ofBox c b) cls (c.realisation x (LegChoice.ofBox c b) cls) :=
    Classical.epsilon_spec ⟨_, hR⟩
  obtain ⟨out, hout, rfl⟩ := trackIntegral?_eq_some hI
  have hhead : ∀ p ∈ ps.head?,
      (c.form.derivativeConstant.evalBall (scaleOf st.bits) st.newtonIters st.taylorTerms
        (b.toBalls (scaleOf st.bits))).Contains (scaleOf st.bits) (p.2.value 0) ∧
      (c.form.phaseConstant.evalBall (scaleOf st.bits) st.newtonIters st.taylorTerms
        (b.toBalls (scaleOf st.bits))).Contains (scaleOf st.bits) (p.2.phase 0) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hstart p hp
    rw [h1, h2]
    exact ⟨ConstantSpec.evalBall_sound hS _ _ _ hxs, ConstantSpec.evalBall_sound hS _ _ _ hxs⟩
  obtain ⟨hres, hlog, -⟩ := integralFold_sound hS c st b hx _ (c.startRoute cls).length d hF hT hTL 0 FBall.zero _ _ 0
    hchain hhead (FBall.zero_sound _) hout
  have hreg : (⟨ps, (c.startRoute cls).length⟩ : Realisation).StartRegular c.form x d :=
    startRegular_of_route c.form x d hF hT hTL hlog _
  -- the realisation integral does not depend on the choice of realisation
  have hint : (c.realisation x (LegChoice.ofBox c b) cls).integral c.form x d =
      (⟨ps, (c.startRoute cls).length⟩ : Realisation).integral c.form x d := by
    by_cases hps : ps = []
    · subst hps
      have hnil : (c.realisation x (LegChoice.ofBox c b) cls).pieces = [] := by
        have := hR'.1.trans hR.1.symm
        simpa using this
      rw [Realisation.integral_of_scored_nil c.form x _ d (by simp [Realisation.scored, hnil]),
        Realisation.integral_of_scored_nil c.form x _ d (by simp [Realisation.scored])]
    · obtain ⟨hag, hpl⟩ := c.realisation_unique_sheet x (LegChoice.ofBox c b) cls _ _ hR hR' hsimple.1 hsimple.2 (hsel hps)
      exact (Realisation.integral_congr c.form x d hpl hag).symm
  rw [hint, Realisation.integral_eq_list c.form x d _ hreg]
  have hsum : integralList c.form x d (⟨ps, (c.startRoute cls).length⟩ : Realisation).scored =
      sumFromFP c.form x d (c.startRoute cls).length 0 ps := by
    rw [sumFromFP_eq, Nat.sub_zero]
    rfl
  rw [hsum]
  simpa using hres

theorem forall₂_drop_mem {α β : Type*} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ (k : ℕ) {p : β}, p ∈ l2.drop k →
      ∃ q ∈ l1.drop k, R q p
  | _, _, List.Forall₂.nil, k, p, hp => by simp at hp
  | _, _, List.Forall₂.cons hab hr, 0, p, hp => by
    simp only [List.drop_zero, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp
    · exact ⟨_, Or.inl rfl, hab⟩
    · obtain ⟨q, hq, hR⟩ := forall₂_drop_mem hr 0 (by simpa using hp)
      exact ⟨q, Or.inr (by simpa using hq), hR⟩
  | _, _, List.Forall₂.cons hab hr, k + 1, p, hp => by
    simpa using forall₂_drop_mem hr k (by simpa using hp)

/-- The computed `F ≠ 0` check gives `PhaseNonvanishing` of every scored piece of the realisation, for a
logarithmic differential, at every `x` of the box. -/
theorem phaseCheck_phase {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (st : Settings) (cls : PeriodClass) (d : ClosedFormDifferential)
    (h : phaseCheck c b st cls d = true) (hd : d = ClosedFormDifferential.logarithmicPhaseDerivative)
    {x : Fin n → ℝ} (hx : b.Mem x) :
    ∀ p ∈ (c.realisation x (LegChoice.ofBox c b) cls).scored, PhaseNonvanishing p := by
  subst hd
  unfold phaseCheck at h
  obtain ⟨I0, hI'⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨tr, htr, hI⟩ := Option.bind_eq_some_iff.1 hI'
  have hS := scaleOf_pos st.bits
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨ps, hF, hchain, hstart, hR, hsimple, hsel, ys, -, -, -, -, -, -, hT, hTL⟩ := c.trackRealisation_realises st b cls htr hx
  have hR' : c.IsRealisation x (LegChoice.ofBox c b) cls
      (c.realisation x (LegChoice.ofBox c b) cls) :=
    Classical.epsilon_spec ⟨_, hR⟩
  obtain ⟨out, hout, -⟩ := trackIntegral?_eq_some hI
  have hhead : ∀ p ∈ ps.head?,
      (c.form.derivativeConstant.evalBall (scaleOf st.bits) st.newtonIters st.taylorTerms
        (b.toBalls (scaleOf st.bits))).Contains (scaleOf st.bits) (p.2.value 0) ∧
      (c.form.phaseConstant.evalBall (scaleOf st.bits) st.newtonIters st.taylorTerms
        (b.toBalls (scaleOf st.bits))).Contains (scaleOf st.bits) (p.2.phase 0) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hstart p hp
    rw [h1, h2]
    exact ⟨ConstantSpec.evalBall_sound hS _ _ _ hxs, ConstantSpec.evalBall_sound hS _ _ _ hxs⟩
  obtain ⟨-, hlog, -⟩ := integralFold_sound hS c st b hx _ (c.startRoute cls).length
    ClosedFormDifferential.logarithmicPhaseDerivative hF hT hTL 0 FBall.zero _ _ 0 hchain hhead
    (FBall.zero_sound _) hout
  have hnz := hlog rfl
  intro p hp
  by_cases hps : ps = []
  · subst hps
    have hnil : (c.realisation x (LegChoice.ofBox c b) cls).pieces = [] := by
      have := hR'.1.trans hR.1.symm
      simpa using this
    simp [Realisation.scored, hnil] at hp
  · obtain ⟨hag, hpl⟩ := c.realisation_unique_sheet x (LegChoice.ofBox c b) cls _ _ hR hR' hsimple.1 hsimple.2 (hsel hps)
    have hp' : p ∈ (c.realisation x (LegChoice.ofBox c b) cls).pieces.drop
        (c.startRoute cls).length := by
      have : (c.realisation x (LegChoice.ofBox c b) cls).prefixLen =
          (c.startRoute cls).length := hR'.2.1
      simpa [Realisation.scored, this] using hp
    obtain ⟨q, hq, hqp⟩ := forall₂_drop_mem hag _ hp'
    obtain ⟨lt, -, hok⟩ := LegLiftOk.forall₂_mem hF q (List.mem_of_mem_drop hq)
    have hqz := hnz q (List.mem_of_mem_drop hq)
    refine ⟨fun u hu => ?_, ?_, ?_⟩
    · have hu' : u ∈ q.1.interior := by rw [hqp.1]; exact hu
      rw [← (hqp.2 u hu').2.2]
      exact hqz.1 u hu'
    · intro w hw
      have hev : p.2.phase =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] q.2.phase := by
        filter_upwards [p.1.eventually_interior] with u hu
        exact ((hqp.2 u (by rw [hqp.1]; exact hu)).2.2).symm
      exact hqz.2.1 w (hw.congr' hev)
    · intro w hw
      have hev : p.2.phase =ᶠ[nhdsWithin (1 : ℝ) (Set.Iio 1)] q.2.phase := by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
        have hu' : u ∈ q.1.interior := by
          rw [hqp.1]; exact p.1.Ioo_subset_interior hu
        exact ((hqp.2 u hu').2.2).symm
      exact hqz.2.2 w (hw.congr' hev)

theorem periodTermEnclosure?_sound {n : ℕ} (st : Settings) (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (t : PeriodTerm) {I : RatInterval}
    (h : periodTermEnclosure? st c b t = some I) {x : Fin n → ℝ} (hlink : TrackIntegralLink st c b x) :
    I.Contains (t.value c (LegChoice.ofBox c b) x) := by
  unfold periodTermEnclosure? at h
  obtain ⟨tr, htr, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨I0, hI0, rfl⟩ := Option.map_eq_some_iff.1 h
  exact periodTermValue_contains (scaleOf_pos st.bits) c _ x t (hlink t.pathClass t.differential tr I0 htr hI0)

theorem valueEnclosureOf_sound_of_link {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (st : Settings) (r : NormalizationRow n) (hok : (valueEnclosureOf c b st r).ok = true)
    {x : Fin n → ℝ} (hx : b.Mem x) (hlink : TrackIntegralLink st c b x) :
    (valueEnclosureOf c b st r).value.Contains (r.value c (LegChoice.ofBox c b) x) := by
  unfold valueEnclosureOf at hok ⊢
  by_cases hc : (routeAdmissible c b st r && (r.periodTerms.map (periodTermEnclosure? st c b)).all Option.isSome &&
      (r.logTerms.map (logTermEnclosure? st b)).all Option.isSome) = true
  · rw [if_pos hc]
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hr, hp⟩, hl⟩ := hc
    have hpos : logTermsPositive b r = true := by
      unfold routeAdmissible at hr
      simp only [Bool.and_eq_true] at hr
      exact hr.1
    exact valueParts_contains st c b (LegChoice.ofBox c b) r hx (periodTermEnclosure? st c b)
      (fun t _ I hI => periodTermEnclosure?_sound st c b t hI hlink) hp hl hpos
  · rw [if_neg hc] at hok
    exact absurd hok (by simp)

/-- Soundness (T25): at every `x` in the box the exact value lies in the interval. -/
theorem valueEnclosureOf_sound {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (st : Settings) (r : NormalizationRow n) (hok : (valueEnclosureOf c b st r).ok = true)
    {x : Fin n → ℝ} (hx : b.Mem x) :
    (valueEnclosureOf c b st r).value.Contains (r.value c (LegChoice.ofBox c b) x) :=
  valueEnclosureOf_sound_of_link c b st r hok hx (trackIntegralLink st c b hx)

/-! ## Partials (§9.7, D130-D133): derivative rows evaluated by the same route -/

/-- `∂ R / ∂ v` as a `CurveFun` (quotient rule), `v ∈ {z, x j, y}`. -/
def CurveFun.pder {n : ℕ} (R : CurveFun n) (v : PVar n) : CurveFun n :=
  ⟨R.num.pder v * R.den - R.num * R.den.pder v, R.den * R.den⟩

/-- A derived row: the partial derivative in `x_j` of a normalization row (D132, D133), syntax over the
terms' classes. The tube part is evaluated by `totalDeriv`; the chart part is `chartDeriv?` (ChartDeriv.lean). -/
structure DerivedRow (n : ℕ) where
  j : Fin n
  terms : List PeriodTerm
  algebraic : ClosedFormScalarExpr n
  logs : List (ℚ × ClosedFormScalarExpr n × ClosedFormScalarExpr n)   -- c, e, ∂_j e

def NormalizationRow.derive {n : ℕ} (r : NormalizationRow n) (j : Fin n) : DerivedRow n :=
  ⟨j, r.periodTerms, ClosedFormComplexPolynomial.dPoly j r.algebraicTerm,
    r.logTerms.map fun l => (l.1, l.2, ClosedFormComplexPolynomial.dPoly j l.2)⟩

/-- D130: the total derivative `∂_j [R(z(s,x), y(s,x))]` at fixed leg parameter, with
`∂_j y = -(P_{x_j} + P_z ∂_j z)/P_y` and `∂_j z = (1-t) ∂_j z₀ + t ∂_j z₁`, as a model (`zx` is `∂_j z`). -/
def CurveFun.totalDeriv {n : ℕ} (S : ℕ) (P : CurvePoly n) (R : CurveFun n) (j : Fin n)
    (xs : Fin n → FBall) (Z Y zx : TModel) : Option TModel :=
  let Py := P.pder .y
  (Py.evalTM S xs Z Y |>.inv? S).bind fun pyi =>
    let yx := TModel.neg (TModel.mul S (TModel.add (P.pder (.x j) |>.evalTM S xs Z Y)
      (TModel.mul S (P.pder .z |>.evalTM S xs Z Y) zx)) pyi)
    (R.den.evalTM S xs Z Y |>.inv? S).map fun di =>
      -- R_{x_j} + R_z ∂_j z + R_y ∂_j y, each as a quotient evaluated by the model calculus
      let ev := fun (v : PVar n) =>
        match ((R.pder v).den.evalTM S xs Z Y |>.inv? S) with
        | none => TModel.const Z.h FBall.zero
        | some ri => TModel.mul S ((R.pder v).num.evalTM S xs Z Y) ri
      let _ := di
      TModel.add (ev (.x j)) (TModel.add (TModel.mul S (ev .z) zx) (TModel.mul S (ev .y) yx))

/-- The row enclosure: the value, and the partials as the values of the derived rows (T43). Rows with period
terms abstain on partials. -/
def rowEnclosureOf {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n) (st : Settings)
    (r : NormalizationRow n) : RowEnclosure n :=
  let v := valueEnclosureOf c b st r
  -- the log partial is `c · ∂e / e` (`logPartialInterval`); partials are meaningless on a degenerate box
  let partialOf : Fin n → Option RatInterval := fun j =>
    if r.periodTerms.isEmpty then
      let d := r.derive j
      some (RatInterval.add (scalarEnclosure b d.algebraic) (logPartialInterval b d.logs))
    else none
  if v.ok && boxesNondegenerate b && (List.finRange n).all fun j => (partialOf j).isSome then
    { toValueEnclosure := v, partials := fun j => (partialOf j).getD ⟨0, 0⟩ }
  else { toValueEnclosure := ⟨false, v.value⟩, partials := fun _ => ⟨0, 0⟩ }

theorem rowEnclosureOf_ok_route {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (st : Settings) (r : NormalizationRow n) (h : (rowEnclosureOf c b st r).ok = true) :
    routeAdmissible c b st r = true := by
  by_contra hne
  have hv : (valueEnclosureOf c b st r).ok = false := by
    unfold valueEnclosureOf
    simp [hne]
  unfold rowEnclosureOf at h
  simp [hv] at h

/-- SOUNDNESS (T25, T43): if the evaluator says `ok`, then at every `x` in the box the exact value of the
row under the box's route and all its partials lie in the returned intervals. -/
theorem rowEnclosureOf_sound {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (st : Settings) (r : NormalizationRow n) (hok : (rowEnclosureOf c b st r).ok = true)
    {x : Fin n → ℝ} (hx : b.Mem x) :
    (rowEnclosureOf c b st r).value.Contains (r.value c (LegChoice.ofBox c b) x) ∧
      ∀ j, ((rowEnclosureOf c b st r).partials j).Contains (r.partial c (LegChoice.ofBox c b) b x j) := by
  have hlink := trackIntegralLink st c b hx
  have hroute := rowEnclosureOf_ok_route c b st r hok
  have hpos : logTermsPositive b r = true := by
    unfold routeAdmissible at hroute
    simp only [Bool.and_eq_true] at hroute
    exact hroute.1
  unfold rowEnclosureOf at hok ⊢
  simp only at hok ⊢
  by_cases hc : ((valueEnclosureOf c b st r).ok && boxesNondegenerate b &&
      (List.finRange n).all fun j => (if r.periodTerms.isEmpty then
        some (RatInterval.add (scalarEnclosure b (r.derive j).algebraic) (logPartialInterval b (r.derive j).logs))
        else none).isSome) = true
  · rw [if_pos hc]
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hv, hb⟩, hall⟩ := hc
    have hcase := periodless_or_dim_zero (P := r.periodTerms.isEmpty = true)
      (fun j => RatInterval.add (scalarEnclosure b (r.derive j).algebraic) (logPartialInterval b (r.derive j).logs)) hall
    have hcase' : r.periodTerms = [] ∨ n = 0 := by
      rcases hcase with h | h
      · exact Or.inl (List.isEmpty_iff.1 h)
      · exact Or.inr h
    refine ⟨valueEnclosureOf_sound_of_link c b st r hv hx hlink, fun j => ?_⟩
    have := rowPartial_contains c (LegChoice.ofBox c b) b r hcase' hb hpos hx j
    rcases hcase with h | h
    · dsimp only
      rw [if_pos h]
      exact this
    · subst h; exact j.elim0
  · rw [if_neg hc] at hok
    exact absurd hok (by simp)

def rowEnclosure {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n) (st : Settings)
    (i : Fin n) : RowEnclosure n := rowEnclosureOf c b st (c.form.normalization i)

theorem rowEnclosure_sound {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (st : Settings) (i : Fin n) (hok : (rowEnclosure c b st i).ok = true) {x : Fin n → ℝ}
    (hx : b.Mem x) :
    (rowEnclosure c b st i).value.Contains
        ((c.form.normalization i).value c (LegChoice.ofBox c b) x) ∧
      ∀ j, ((rowEnclosure c b st i).partials j).Contains (rowPartial c (LegChoice.ofBox c b) b x i j) :=
  rowEnclosureOf_sound c b st _ hok hx

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.trackIntegralLink
#print axioms CatalanCore.Uniform.Decay.Machine.routeAdmissible_sound
#print axioms CatalanCore.Uniform.Decay.Machine.valueEnclosureOf_sound
#print axioms CatalanCore.Uniform.Decay.Machine.rowEnclosureOf_sound
#print axioms CatalanCore.Uniform.Decay.Machine.rowEnclosure_sound
#print axioms CatalanCore.Uniform.Decay.Machine.integralFold_sound
#print axioms CatalanCore.Uniform.Decay.Machine.legLift_exists
#print axioms CatalanCore.Uniform.Decay.Machine.legLiftOk_mk
#print axioms CatalanCore.Uniform.Decay.Machine.legStep_sound
#print axioms CatalanCore.Uniform.Decay.Machine.phaseGood_ray
#print axioms CatalanCore.Uniform.Decay.Machine.IntrinsicSolvedCurveData.trackFrom_sound
#print axioms CatalanCore.Uniform.Decay.Machine.IntrinsicSolvedCurveData.trackOne_sound
#print axioms CatalanCore.Uniform.Decay.Machine.IntrinsicSolvedCurveData.trackAfter_cases
#print axioms CatalanCore.Uniform.Decay.Machine.phaseCheck_phase
#print axioms CatalanCore.Uniform.Decay.Machine.IntrinsicSolvedCurveData.trackRealisation_realises
