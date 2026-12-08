module

public import CatalanCore.Uniform.Decay.Machine.Eval.Model
public import CatalanCore.Uniform.Decay.Machine.Hadamard
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartLemmas
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartCore
public import CatalanCore.Uniform.Decay.Machine.Period.Transform
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartBranch
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailBalls
public import CatalanCore.Uniform.Decay.Machine.Eval.FixedRoot

@[expose] public section

/-!# DF05 restated: end charts, validity, finite parts (PERIOD-SPEC §3.5, §3.7, §9.2, §9.3, §10.13.3)

An end of a leg at a branch point, a pole, a fold or infinity is evaluated in a chart: the blow-up
`(z, y) = (a + κ' τ^e, y0 + τ^k w)` of the (optionally inverted) curve. Validity is identities in `x`
plus Krawczyk on `Q` (no Taylor model). The finite part follows `Machine/Hadamard`.

Readings recorded in NOTES-restate.md: `EndChart` carries `kap` (the `κ'` of D017 that D100 omits);
any ramification `e ≥ 1` (the chart parameter `τ*` is an `e`-th root ball, `FBall.root?`); `poleOrder` and `finitePartAdmissible` read D057 on the
blown-up numerator and denominator.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval

/-- The evaluation datum of an end place (D100, D35 with `invY`, `exactOrdinate`, `kap`). -/
structure EndChart (n : ℕ) where
  invZ : Bool
  κ : ℤ
  invY : Bool
  a : ClosedFormComplexExpr n
  y0 : ClosedFormComplexExpr n
  e : ℕ
  k : ℕ
  exactOrdinate : Bool
  /-- `κ'`: `z - a = κ' τ^e`. -/
  kap : ClosedFormComplexExpr n

/-- Reciprocal in `y` padded to degree `D`: coefficient `k ↦ coeff (D - k)`. -/
def CurvePoly.revTo {n : ℕ} (P : CurvePoly n) (D : ℕ) : CurvePoly n :=
  ⟨D, fun k => P.coeffAt (D - k.val)⟩

/-- The chart curve (D101): inversion in `z`, then reciprocal in `y`. -/
def EndChart.curve {n : ℕ} (ch : EndChart n) (P : CurvePoly n) : CurvePoly n :=
  let P1 := if ch.invZ then P.inf ch.κ else P
  if ch.invY then P1.rev else P1

/-- The chart differential (D102): `R.inf` then `y ↦ 1/v` (both parts reversed to a common degree). -/
def EndChart.differential {n : ℕ} (ch : EndChart n) (R : CurveFun n) : CurveFun n :=
  let R1 := if ch.invZ then R.inf ch.κ else R
  if ch.invY then ⟨R1.num.revTo (max R1.num.deg R1.den.deg), R1.den.revTo (max R1.num.deg R1.den.deg)⟩
  else R1

/-- `X ≡ cf · Q0` as an identity in `(τ, x)` (D105). -/
def CurvePoly.identityMod {n : ℕ} (X Q0 cf : CurvePoly n) : Bool := (X - cf * Q0).identityZero

/-- The coefficient polynomial of the lowest power of the base variable (the chart variable `τ`). -/
def CurvePoly.lowCoeff {n : ℕ} (P : CurvePoly n) : CurvePoly n :=
  ⟨P.deg, fun k => CFP.zCoeff (P.coeff k) P.lowOrder⟩

/-- `Q(0, w)`: the `τ^0` coefficient of each `w`-coefficient. -/
def CurvePoly.atTauZero {n : ℕ} (P : CurvePoly n) : CurvePoly n :=
  ⟨P.deg, fun k => CFP.zCoeff (P.coeff k) 0⟩

/-! ## The chart of an end (D055, D103) -/

/-- Orders of the numerator and denominator of `R` after the blow-up (`(N_num, N_den)`). -/
def EndChart.orders {n : ℕ} (ch : EndChart n) (R : CurveFun n) : ℕ × ℕ :=
  let Rc := ch.differential R
  ((Rc.num.blowUp ch.a ch.kap ch.y0 ch.e ch.k).2, (Rc.den.blowUp ch.a ch.kap ch.y0 ch.e ch.k).2)

/-- Pole order of the chart integrand `R ∂_τ z` (D057): `max 0 (N_den - N_num - (e - 1))`. -/
def EndChart.poleOrder {n : ℕ} (ch : EndChart n) (R : CurveFun n) : ℕ :=
  let o := ch.orders R
  o.2 - (o.1 + (ch.e - 1))

/-- Finite-part admissibility: no pole, or every principal-part coefficient that is not a pure power of
the uniformiser vanishes by the generator's cofactors (identities modulo `Q(0, w)`). -/
def EndChart.finitePartAdmissible {n : ℕ} (ch : EndChart n) (P : CurvePoly n) (R : CurveFun n)
    (cert : PrincipalCert n) : Bool :=
  decide (ch.poleOrder R = 0) ||
  (let Q0 := ((ch.curve P).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.atTauZero
   let X := ((ch.differential R).num.blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.lowCoeff
   !cert.cof.isEmpty && cert.cof.all (X.identityMod Q0))

/-- `P(a, y0) ≡ 0` as a polynomial identity in `x` (D106 item 1; required for an exact ordinate). -/
def CurvePoly.vanishesAt {n : ℕ} (P : CurvePoly n) (a y0 : ClosedFormComplexExpr n) : Bool :=
  ((List.finRange (P.deg + 1)).foldr
    (fun k acc => ClosedFormComplexPolynomial.add
      (ClosedFormComplexPolynomial.mul
        (ClosedFormComplexPolynomial.subst (ClosedFormComplexPolynomial.ofExpr a) (P.coeff k))
        (ClosedFormComplexPolynomial.pow (ClosedFormComplexPolynomial.ofExpr y0) k.val)) acc)
    ClosedFormComplexPolynomial.zero).isZero

/-- The chart of the end `which` (`0` start, `1` finish) of a leg (D103): `some` at EVERY end that is
polar, a kink, ramified or at infinity (also the unramified polar `(e, k) = (1, 0)`); `none` at a regular
base end. -/
def IntrinsicSolvedCurveData.endChart {n : ℕ} (c : IntrinsicSolvedCurveData n) (l : LegSpec n)
    (placeIdx : ℕ) (which : ℕ) : Option (EndChart n) :=
  match c.marking.places[placeIdx]? with
  | none => none
  | some pl =>
    let polar := c.form.polar.any fun p => decide (p.place = placeIdx)
    let kink := c.form.kinks.any fun p => decide (p.place = placeIdx)
    let dir : ClosedFormComplexExpr n := match which with
      | 0 => ⟨l.finish.realPart ++ CandidatePolynomial.neg l.start.realPart,
              l.finish.imagPart ++ CandidatePolynomial.neg l.start.imagPart⟩
      | _ => ⟨l.start.realPart ++ CandidatePolynomial.neg l.finish.realPart,
              l.start.imagPart ++ CandidatePolynomial.neg l.finish.imagPart⟩
    match pl.base, pl.selector with
    | .infinity, .atInfinity κ v0 e k =>
      some ⟨true, κ, false, ⟨[], []⟩, v0, e, k, true, ⟨[], [⟨-1, fun _ => 0⟩]⟩⟩
    | .finite a, .exact y0 e k => some ⟨false, 0, false, a, y0, e, k, true, dir⟩
    | .finite a, .near y0 =>
      if polar || kink then some ⟨false, 0, false, a, y0, 1, 0, false, dir⟩ else none
    | .finite a, .ordinal _ _ _ =>
      if polar || kink then some ⟨false, 0, false, a, ⟨[], []⟩, 1, 0, false, dir⟩ else none
    | _, _ => none

/-- Closed-form equality as a computed identity (sparse polynomials, both parts). -/
def _root_.CatalanCore.Uniform.Decay.Class.CurveSign.ClosedFormComplexExpr.eqCheck {n : ℕ} (p q : ClosedFormComplexExpr n) : Bool :=
  (CandidatePolynomial.normalize (p.realPart ++ CandidatePolynomial.neg q.realPart)).isEmpty &&
  (CandidatePolynomial.normalize (p.imagPart ++ CandidatePolynomial.neg q.imagPart)).isEmpty

theorem _root_.CatalanCore.Uniform.Decay.Class.CurveSign.ClosedFormComplexExpr.eqCheck_sound {n : ℕ} {p q : ClosedFormComplexExpr n}
    (h : p.eqCheck q = true) (x : Fin n → ℝ) : cpt x p = cpt x q := by
  simp only [ClosedFormComplexExpr.eqCheck, Bool.and_eq_true, List.isEmpty_iff] at h
  apply Complex.ext
  · exact CandidatePolynomial.eval_eq_of_normalize_difference _ _ _ _ h.1
  · exact CandidatePolynomial.eval_eq_of_normalize_difference _ _ _ _ h.2

/-- The chart parameter `τ*` of the tail's start (§10.13.3, rulings 5-6 Dec): the tail runs from the tube's end
`t₁`, and `κ' τ*^e = z(t₁) - a` over the ball of `z(t₁) - a` (certified nonzero). The leg ends at the place
(`l.finish ≡ a`, a computed identity). Finite ends only, any `e ≥ 1`; for `e = 2` the principal square
root, for `e ≥ 3` the root ball of `FBall.root?` (`FixedRoot`; the sheet is the one the hand-off check `wDisc?` selects). An inverted chart (end at infinity, radial ray) has its own tail data (`τ^e = 1/z`) and abstains here. -/
def EndChart.tauGuard {n : ℕ} (ch : EndChart n) (l : LegSpec n) : Bool :=
  !ch.invZ && !ch.invY && l.finish.eqCheck ch.a && decide (1 ≤ ch.e) &&
    (match l.shape with | .ray => false | _ => true)

def EndChart.tauStar? {n : ℕ} (S : ℕ) (ch : EndChart n) (l : LegSpec n) (xs : Fin n → FBall) (t₁ : ℚ) :
    Option FBall :=
  if ch.tauGuard l then
    let d := FBall.sub (l.pointBall S xs t₁) (ch.a.evalBall S xs)
    if d.ne0 then
      (FBall.inv? S (ch.kap.evalBall S xs)).bind fun ki =>
        let q := FBall.mul S d ki
        if ch.e = 1 then some q else if ch.e = 2 then FBall.sqrt? S q else FBall.root? S ch.e q
    else none
  else none

/-- The ball covering the segment `[0, τ*]`. -/
def tauCover (t : FBall) : FBall := ⟨t.re / 2, t.im / 2, t.rad + (t.l1 + 1) / 2 + 1⟩

/-- The chart branch's `y`-ball at the hand-off: `y0 + τ*^k · W`. -/
def EndChart.handoffBall {n : ℕ} (S : ℕ) (ch : EndChart n) (xs : Fin n → FBall) (tauS W : FBall) : FBall :=
  FBall.add (ch.y0.evalBall S xs) (FBall.mul S (FBall.pow S tauS ch.k) W)

/-- The chart's `w`-disc (ruling 2): a disc of the root cover of `Q(0, ·)` whose chart image `y0 + τ*^k W` lies
inside the tube's end disc. -/
def EndChart.wDisc? {n : ℕ} (S : ℕ) (st : Settings) (ch : EndChart n) (f : CurveForm n)
    (xs : Fin n → FBall) (tail : TubePiece) (tauS : FBall) : Option FBall :=
  let Q0 := ((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.atTauZero
  let rc := RootCover.generate S st Q0 xs FBall.zero
  if rc.check S Q0 xs FBall.zero then
    ((List.finRange Q0.deg).find? fun i =>
      fballSubset (ch.handoffBall S xs tauS (rc.discs i)) tail.disc).map rc.discs
  else none


def EndChart.valid {n : ℕ} (S : ℕ) (st : Settings) (ch : EndChart n) (f : CurveForm n)
    (xs : Fin n → FBall) (cert : PrincipalCert n) (tail : TubePiece) (zr tauS : FBall) : Bool :=
  let Pc := ch.curve f.poly
  let Q := (Pc.blowUp ch.a ch.kap ch.y0 ch.e ch.k).1
  let Zτ := tauDisc tauS
  match ch.wDisc? S st f xs tail tauS with
  | none => false
  | some W =>
    !ch.invZ && !ch.invY && decide (1 ≤ ch.e) &&
    (!ch.exactOrdinate || Pc.vanishesAt ch.a ch.y0) &&
    krawczykDisc S Q xs Zτ W &&
    (!(decide (ch.k = 0) && ch.exactOrdinate) ||
      (fballSubset FBall.zero W && (CFP.zCoeff (Q.coeffAt 0) 0).isZero)) &&
    ch.finitePartAdmissible f.poly f.secondDerivative cert &&
    (f.poly.lead.evalBall S xs zr).ne0 &&
    (((ch.differential f.secondDerivative).den.blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.evalBall S xs Zτ W).ne0

/-- The sub-leg of `l` between the parameters `a` and `b` (a chord). -/
def Leg.restrictTo (l : Leg) (a b : ℝ) : Leg := ⟨.chord, l.point a, l.point b⟩

/-- The chart point at `x` (D107): `(a, y0)` in chart coordinates. -/
noncomputable def EndChart.placeAt {n : ℕ} (ch : EndChart n) (x : Fin n → ℝ) : ℂ × ℂ :=
  (cpt x ch.a, cpt x ch.y0)

/-- The tail data of a leg: the `z`-range of `[t₁, 1]` and `τ*` (the computed balls the chart check reads). -/
def TailData {n : ℕ} (S : ℕ) (ch : EndChart n) (l : LegSpec n) (xs : Fin n → FBall) (tail : TubePiece)
    (zr tauS : FBall) : Prop :=
  zr = l.pieceBall S xs tail.t₁ 1 ∧ ch.tauStar? S l xs tail.t₁ = some tauS

theorem cpolyAt_zCoeff_zero {n : ℕ} (c : CFP n) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (c.zCoeff 0) x z = cpolyAt c x 0 := by
  have key : ∀ p : CandidatePolynomial (CandidateKept n),
      CandidatePolynomial.eval (Rat.castHom ℂ) (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ)))
        ((p.filter fun t => decide (t.powers none = 0)).map fun t =>
          (⟨t.coeff, fun i => if i = none then 0 else t.powers i⟩ : CandidateMonomial (CandidateKept n))) =
      CandidatePolynomial.eval (Rat.castHom ℂ) (fun i : CandidateKept n => i.elim 0 (fun j => (x j : ℂ))) p := by
    intro p
    induction p with
    | nil => simp [CandidatePolynomial.eval]
    | cons t rest ih =>
      by_cases ht : t.powers none = 0
      · simp only [List.filter_cons, decide_eq_true_eq, ht, if_true, List.map_cons]
        simp only [CandidatePolynomial.eval, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        congr 1
        simp only [CandidatePolynomial.evalMonomial, Fintype.prod_option, Option.elim_none, Option.elim_some,
          if_true, ht]
        simp
      · simp only [List.filter_cons, decide_eq_true_eq, ht, if_false]
        simp only [CandidatePolynomial.eval, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        have : CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
            (fun i : CandidateKept n => i.elim 0 (fun j => (x j : ℂ))) t = 0 := by
          simp only [CandidatePolynomial.evalMonomial, Fintype.prod_option, Option.elim_none]
          rw [zero_pow ht]; simp
        rw [this, zero_add]
  unfold cpolyAt CFP.zCoeff
  simp only [key]

theorem cpolyAt_eq_zero_of_isZero {n : ℕ} {c : CFP n} (h : c.isZero = true) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt c x z = 0 := by
  simp only [ClosedFormComplexPolynomial.isZero, Bool.and_eq_true, List.isEmpty_iff] at h
  have h1 := CandidatePolynomial.eval_normalize (Rat.castHom ℂ)
    (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) c.realCoefficients
  have h2 := CandidatePolynomial.eval_normalize (Rat.castHom ℂ)
    (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) c.imagCoefficients
  rw [h.1] at h1; rw [h.2] at h2
  unfold cpolyAt
  rw [← h1, ← h2]; simp [CandidatePolynomial.eval]

theorem EndChart.tauStar?_sound {n S : ℕ} (hS : 0 < S) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {ch : EndChart n} {l : LegSpec n} {t₁ : ℚ} {tauS : FBall}
    (h : ch.tauStar? S l xs t₁ = some tauS) :
    ch.invZ = false ∧ ch.invY = false ∧ l.shape ≠ LegShape.ray ∧
      cpt x l.finish = cpt x ch.a ∧ 1 ≤ ch.e ∧
      ∃ τs : ℂ, tauS.Contains S τs ∧ τs ≠ 0 ∧
        cpt x ch.kap * τs ^ ch.e = (l.at x).point (t₁ : ℝ) - cpt x ch.a := by
  unfold EndChart.tauStar? at h
  by_cases hg : ch.tauGuard l = true
  swap
  · rw [if_neg hg] at h; exact absurd h (by simp)
  rw [if_pos hg] at h
  have hg' := hg
  simp only [EndChart.tauGuard, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg'
  obtain ⟨⟨⟨⟨hZ, hY⟩, hfin⟩, he⟩, hsh⟩ := hg'
  have hsh' : l.shape ≠ LegShape.ray := by
    intro hr; rw [hr] at hsh; simp at hsh
  have hfin' := ClosedFormComplexExpr.eqCheck_sound hfin x
  refine ⟨hZ, hY, hsh', hfin', he, ?_⟩
  set d := FBall.sub (l.pointBall S xs t₁) (ch.a.evalBall S xs) with hd
  by_cases hdn : d.ne0 = true
  swap
  · rw [if_neg hdn] at h; exact absurd h (by simp)
  rw [if_pos hdn] at h
  have hdc : d.Contains S ((l.at x).point (t₁ : ℝ) - cpt x ch.a) :=
    FBall.sub_sound (LegSpec.pointBall_sound hS l hxs t₁) (cexprEvalBall_sound hS hxs ch.a)
  have hd0 := FBall.ne0_sound hS hdc hdn
  cases hinv : FBall.inv? S (ch.kap.evalBall S xs) with
  | none => rw [hinv] at h; simp at h
  | some ki =>
    rw [hinv] at h
    simp only [Option.bind_some] at h
    obtain ⟨hκ0, hkic⟩ := FBall.inv?_sound hS (cexprEvalBall_sound hS hxs ch.kap) hinv
    have hq := FBall.mul_sound hS hdc hkic
    set q0 := ((l.at x).point (t₁ : ℝ) - cpt x ch.a) * (cpt x ch.kap)⁻¹ with hq0
    have hq0ne : q0 ≠ 0 := mul_ne_zero hd0 (inv_ne_zero hκ0)
    by_cases he1 : ch.e = 1
    · rw [if_pos he1] at h
      obtain rfl := Option.some.inj h
      refine ⟨q0, hq, hq0ne, ?_⟩
      rw [he1, pow_one, hq0]; field_simp
    · rw [if_neg he1] at h
      by_cases he2 : ch.e = 2
      · rw [if_pos he2] at h
        have hs := FBall.sqrt?_sound hS hq h
        refine ⟨csqrt q0, hs, ?_, ?_⟩
        · intro h0
          have := csqrt_sq q0
          rw [h0, zero_mul] at this
          exact hq0ne this.symm
        · rw [he2, pow_two, csqrt_sq, hq0]; field_simp
      · rw [if_neg he2] at h
        obtain ⟨-, s, hs, hse, hs0, -⟩ := FBall.root?_sound hS hq h
        refine ⟨s, hs, hs0, ?_⟩
        rw [hse, hq0]; field_simp

theorem EndChart.valid_spec {n S : ℕ} {st : Settings} {ch : EndChart n} {f : CurveForm n}
    {xs : Fin n → FBall} {cert : PrincipalCert n} {tail : TubePiece} {zr tauS : FBall}
    (h : ch.valid S st f xs cert tail zr tauS = true) :
    ∃ W, ch.wDisc? S st f xs tail tauS = some W ∧ ch.invZ = false ∧ ch.invY = false ∧
      1 ≤ ch.e ∧
      krawczykDisc S ((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1 xs (tauDisc tauS) W = true ∧
      (ch.exactOrdinate = true → (ch.curve f.poly).vanishesAt ch.a ch.y0 = true) ∧
      (ch.k = 0 → ch.exactOrdinate = true → fballSubset FBall.zero W = true ∧
        (CFP.zCoeff (((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.coeffAt 0) 0).isZero = true) := by
  unfold EndChart.valid at h
  cases hw : ch.wDisc? S st f xs tail tauS with
  | none => rw [hw] at h; simp at h
  | some W =>
    rw [hw] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hZ, hY⟩, he⟩, hv⟩, hk⟩, hk0⟩, _⟩, _⟩, _⟩ := h
    refine ⟨W, rfl, hZ, hY, he, hk, ?_, ?_⟩
    · intro hex
      simpa [hex] using hv
    · intro hk0' hex
      simpa [hk0', hex] using hk0

theorem EndChart.wDisc?_spec {n S : ℕ} {st : Settings} {ch : EndChart n} {f : CurveForm n}
    {xs : Fin n → FBall} {tail : TubePiece} {tauS W : FBall}
    (h : ch.wDisc? S st f xs tail tauS = some W) :
    fballSubset (ch.handoffBall S xs tauS W) tail.disc = true := by
  unfold EndChart.wDisc? at h
  simp only [] at h
  split_ifs at h with hc
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    have h2 := List.find?_some hi
    simpa using h2

/-- T8: end limit (rulings 5-6 Dec). A tracked lift whose tube pieces lie in the discs (`hdisc`, the conclusion
of `trackLeg_sound`) and whose last tube disc holds exactly one root over the tube's end (`htube`, the computed
`krawczykDisc` of the last piece) meets the chart branch at `t₁` and so converges, at the marked place's base
point, to `y*`; `y* = y0` when the ordinate is exact or `k ≥ 1`. -/
theorem end_limit {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail : TubePiece)
    (zr tauS : FBall) (ch : EndChart n) (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hv : ch.valid S st f (b.toBalls S) cert tail zr tauS = true)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioo (tail.t₀ : ℝ) 1))
    (hs : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t)) :
    ∃ y' : ℂ, Filter.Tendsto (fun t => ((l.at x).point t, s.y t)) (nhdsWithin 1 (Set.Iio 1))
        (nhds (cpt x ch.a, y')) ∧
      ((ch.exactOrdinate = true ∨ 1 ≤ ch.k) → y' = cpt x ch.y0) := by
  classical
  set xs := b.toBalls S with hxsdef
  have hxs : ∀ j, (xs j).Contains S (x j) := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨-, htau⟩ := htd
  obtain ⟨hZ, hY, hshape, hfin, he, τs, hτsc, hτs0, hτs⟩ := EndChart.tauStar?_sound hS hxs htau
  obtain ⟨W, hwd, -, -, -, hkraw, hexact, hk0⟩ := EndChart.valid_spec hv
  have hPc : ch.curve f.poly = f.poly := by simp [EndChart.curve, hZ, hY]
  have hPe : ∀ z y : ℂ, (ch.curve f.poly).eval x z y = f.poly.eval x z y := fun z y => by rw [hPc]
  set Qb := (ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k with hQb
  have hblow : ∀ τ w : ℂ, τ ≠ 0 → τ ^ Qb.2 * Qb.1.eval x τ w =
      f.poly.eval x (cpt x ch.a + cpt x ch.kap * τ ^ ch.e) (cpt x ch.y0 + τ ^ ch.k * w) := by
    intro τ w hτ
    have := CurvePoly.blowUp_eval_proved (ch.curve f.poly) ch.a ch.kap ch.y0 ch.e ch.k x τ w hτ
    rw [hPe] at this
    exact this
  -- the compact `w`-disc and the `τ`-disc as sets
  let Wset : Set ℂ := {w | W.Contains S w}
  let Tset : Set ℂ := {τ | (tauDisc tauS).Contains S τ}
  have hWc : IsCompact Wset := by
    have : Wset = Metric.closedBall (W.cen S) ((W.rad : ℝ) / S) := by
      ext w; simp [Wset, FBall.Contains, Metric.mem_closedBall, dist_eq_norm]
    rw [this]; exact isCompact_closedBall _ _
  have hT : ∀ τ ∈ Tset, ∃! w, w ∈ Wset ∧ Qb.1.eval x τ w = 0 := fun τ hτ =>
    (krawczykDisc_sound hS hxs hτ hkraw).1
  have hseg : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → ((r : ℂ) * τs) ∈ Tset := fun r hr =>
    tauDisc_segment hS hτsc hr
  -- the leg
  have hsub : ((tail.t₁ : ℝ)) < 1 := ht1
  have hzleg : ∀ t : ℝ, (l.at x).point t = cpt x ch.a +
      cpt x ch.kap * τs ^ ch.e * (((1 - t) / (1 - (tail.t₁ : ℝ)) : ℝ) : ℂ) := by
    intro t
    have hv' : (l.at x).velocity = cpt x ch.a - cpt x l.start := by
      unfold Leg.velocity
      cases hsh : l.shape <;> simp [LegSpec.at, hsh, hfin] at hshape ⊢
    have h1 := hτs
    rw [Leg.point_eq, hv'] at h1
    rw [Leg.point_eq, hv']
    have hne : (1 : ℂ) - (tail.t₁ : ℂ) ≠ 0 := by
      intro h
      have h' : (1 : ℝ) - (tail.t₁ : ℝ) = 0 := by exact_mod_cast h
      linarith
    have hst : (l.at x).start = cpt x l.start := rfl
    rw [hst] at h1 ⊢
    rw [h1]
    push_cast
    field_simp
    ring
  have hτsT : τs ∈ Tset := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨v, ⟨hvW, hvq⟩, -⟩ := hT τs hτsT
  have hz1 : (l.at x).point (tail.t₁ : ℝ) = cpt x ch.a + cpt x ch.kap * τs ^ ch.e := by rw [hτs]; ring
  have hy1 : f.poly.eval x ((l.at x).point (tail.t₁ : ℝ)) (cpt x ch.y0 + τs ^ ch.k * v) = 0 := by
    have := hblow τs v hτs0
    rw [hvq, mul_zero] at this
    rw [hz1]; exact this.symm
  have hhand := EndChart.wDisc?_spec hwd
  have hy1disc : tail.disc.Contains S (cpt x ch.y0 + τs ^ ch.k * v) :=
    fballSubset_sound hS hhand
      (FBall.add_sound (cexprEvalBall_sound hS hxs ch.y0)
        (FBall.mul_sound hS (FBall.pow_sound hS hτsc ch.k) hvW))
  have hsT1 : tail.disc.Contains S (s.y (tail.t₁ : ℝ)) := by
    have hcl : IsClosed {y : ℂ | tail.disc.Contains S y} := by
      have : {y : ℂ | tail.disc.Contains S y} =
          Metric.closedBall (tail.disc.cen S) ((tail.disc.rad : ℝ) / S) := by
        ext y; simp [FBall.Contains, Metric.mem_closedBall, dist_eq_norm]
      rw [this]; exact Metric.isClosed_closedBall
    have hcw : ContinuousAt s.y (tail.t₁ : ℝ) := hsc.continuousAt (Ioo_mem_nhds ht01 ht1)
    have hcw' : Filter.Tendsto s.y (nhdsWithin (tail.t₁ : ℝ) (Set.Iio (tail.t₁ : ℝ))) (nhds (s.y tail.t₁)) :=
      hcw.tendsto.mono_left nhdsWithin_le_nhds
    refine hcl.mem_of_tendsto hcw' ?_
    filter_upwards [Ioo_mem_nhdsLT ht01] with t ht using hdisc t ht
  have huniq := (krawczykDisc_sound hS hxs
    (LegSpec.pieceBall_sound hS l hxs tail.t₀ tail.t₁ (t := (tail.t₁ : ℝ)) ⟨ht01.le, le_rfl⟩) htube).1
  have hsy : s.y (tail.t₁ : ℝ) = cpt x ch.y0 + τs ^ ch.k * v :=
    huniq.unique ⟨hsT1, (hs _ ⟨ht01, ht1⟩).1⟩ ⟨hy1disc, hy1⟩
  obtain ⟨y', hlim, hy'⟩ := end_limit_core f.poly Qb.1 x Qb.2 ch.e ch.k (by omega) (cpt x ch.a)
    (cpt x ch.kap) (cpt x ch.y0) hblow hWc hT hτs0 hseg ht1 (z := fun t => (l.at x).point t) hzleg
    ht01 hsc (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2) ⟨v, hvW, hvq, hsy⟩
  refine ⟨y', hlim, fun hcase => hy' ?_⟩
  by_cases hk1 : 1 ≤ ch.k
  · exact Or.inl hk1
  · right
    have hk : ch.k = 0 := by omega
    have hex : ch.exactOrdinate = true := by
      rcases hcase with h | h
      · exact h
      · omega
    obtain ⟨hsub0, hz0⟩ := hk0 hk hex
    refine ⟨fballSubset_sound hS hsub0 (FBall.zero_sound S), ?_⟩
    have h0 := cpolyAt_eq_zero_of_isZero hz0 x 0
    rw [cpolyAt_zCoeff_zero] at h0
    unfold CurvePoly.eval
    rw [Fin.sum_univ_succ]
    simp only [CurvePoly.coeffAt, Nat.succ_pos, dif_pos] at h0
    simpa using h0

theorem EndChart.valid_spec2 {n S : ℕ} {st : Settings} {ch : EndChart n} {f : CurveForm n}
    {xs : Fin n → FBall} {cert : PrincipalCert n} {tail : TubePiece} {zr tauS W : FBall}
    (h : ch.valid S st f xs cert tail zr tauS = true) (hw : ch.wDisc? S st f xs tail tauS = some W) :
    (f.poly.lead.evalBall S xs zr).ne0 = true ∧
      (((ch.differential f.secondDerivative).den.blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.evalBall S xs
        (tauDisc tauS) W).ne0 = true := by
  unfold EndChart.valid at h
  rw [hw] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2⟩

theorem hasDerivAt_primitive_Ioo {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Ioo 0 1)) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v => ∫ w in (1 / 2 : ℝ)..v, g w) (g u) u := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hint : IntervalIntegrable g MeasureTheory.volume (1 / 2) u := by
    apply ContinuousOn.intervalIntegrable
    exact hg.mono (Set.OrdConnected.uIcc_subset Set.ordConnected_Ioo hhalf hu)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hg.stronglyMeasurableAtFilter isOpen_Ioo u hu) (hg.continuousAt (Ioo_mem_nhds hu.1 hu.2))


/-- T41: the tail lift is admissible on the tail leg `[t₁, 1]` (reparametrised to `[0, 1]`): the chart branch is
a continuous simple root over the open leg (`P_y τ^k = τ^N Q_w ≠ 0`), `lead` and `den F''` are `ne0` over the
tail ranges, and `F'`, `F` are primitives of the continuous integrands. -/
theorem tail_liftAdmissible {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hv : ch.valid S st f (b.toBalls S) cert tail zr tauS = true) (ht1 : (tail.t₁ : ℝ) < 1) :
    ∃ s : SheetLift, f.LiftAdmissible x ((l.at x).restrictTo tail.t₁ 1) s := by
  classical
  set xs := b.toBalls S with hxsdef
  have hxs : ∀ j, (xs j).Contains S (x j) := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨hzr, htau⟩ := htd
  obtain ⟨hZ, hY, hshape, hfin, he, τs, hτsc, hτs0, hτs⟩ := EndChart.tauStar?_sound hS hxs htau
  obtain ⟨W, hwd, -, -, -, hkraw, hexact, hk0⟩ := EndChart.valid_spec hv
  have hPc : ch.curve f.poly = f.poly := by simp [EndChart.curve, hZ, hY]
  have hPe : ∀ z y : ℂ, (ch.curve f.poly).eval x z y = f.poly.eval x z y := fun z y => by rw [hPc]
  set Qb := (ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k with hQb
  have hblow : ∀ τ w : ℂ, τ ≠ 0 → τ ^ Qb.2 * Qb.1.eval x τ w =
      f.poly.eval x (cpt x ch.a + cpt x ch.kap * τ ^ ch.e) (cpt x ch.y0 + τ ^ ch.k * w) := by
    intro τ w hτ
    have := CurvePoly.blowUp_eval_proved (ch.curve f.poly) ch.a ch.kap ch.y0 ch.e ch.k x τ w hτ
    rw [hPe] at this
    exact this
  let Wset : Set ℂ := {w | W.Contains S w}
  let Tset : Set ℂ := {τ | (tauDisc tauS).Contains S τ}
  have hWc : IsCompact Wset := by
    have : Wset = Metric.closedBall (W.cen S) ((W.rad : ℝ) / S) := by
      ext w; simp [Wset, FBall.Contains, Metric.mem_closedBall, dist_eq_norm]
    rw [this]; exact isCompact_closedBall _ _
  have hT : ∀ τ ∈ Tset, ∃! w, w ∈ Wset ∧ Qb.1.eval x τ w = 0 := fun τ hτ =>
    (krawczykDisc_sound hS hxs hτ hkraw).1
  have hsimp : ∀ τ ∈ Tset, ∀ w ∈ Wset, Qb.1.eval x τ w = 0 → (Qb.1.pder .y).eval x τ w ≠ 0 :=
    fun τ hτ w hw hq => (krawczykDisc_sound hS hxs hτ hkraw).2 w hw hq
  have hseg : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → ((r : ℂ) * τs) ∈ Tset := fun r hr =>
    tauDisc_segment hS hτsc hr
  have hzleg : ∀ t : ℝ, (l.at x).point t = cpt x ch.a +
      cpt x ch.kap * τs ^ ch.e * (((1 - t) / (1 - (tail.t₁ : ℝ)) : ℝ) : ℂ) := by
    intro t
    have hv' : (l.at x).velocity = cpt x ch.a - cpt x l.start := by
      unfold Leg.velocity
      cases hsh : l.shape <;> simp [LegSpec.at, hsh, hfin] at hshape ⊢
    have h1 := hτs
    rw [Leg.point_eq, hv'] at h1
    rw [Leg.point_eq, hv']
    have hne : (1 : ℂ) - (tail.t₁ : ℂ) ≠ 0 := by
      intro h
      have h' : (1 : ℝ) - (tail.t₁ : ℝ) = 0 := by exact_mod_cast h
      linarith
    have hst : (l.at x).start = cpt x l.start := rfl
    rw [hst] at h1 ⊢
    rw [h1]
    push_cast
    field_simp
    ring
  obtain ⟨yc, hyc, hroot, hsimpl, hform, -⟩ := chart_branch f.poly Qb.1 x Qb.2 ch.e ch.k (by omega)
    (cpt x ch.a) (cpt x ch.kap) (cpt x ch.y0) hblow hWc hT hsimp hτs0 hseg
    (z := fun t => (l.at x).point t) ht1 hzleg
  -- the reparametrised leg
  set t₁ : ℝ := (tail.t₁ : ℝ) with ht₁def
  let tt : ℝ → ℝ := fun u => t₁ + u * (1 - t₁)
  have hsub : 0 < 1 - t₁ := by linarith
  have httI : ∀ u ∈ Set.Ioo (0 : ℝ) 1, tt u ∈ Set.Ico t₁ 1 := by
    intro u hu
    refine ⟨?_, ?_⟩
    · show t₁ ≤ t₁ + u * (1 - t₁); nlinarith [hu.1]
    · show t₁ + u * (1 - t₁) < 1; nlinarith [hu.2]
  -- chart ranges
  have hzrdef : zr = l.pieceBall S xs tail.t₁ 1 := hzr
  have hzin : ∀ u ∈ Set.Ioo (0 : ℝ) 1, zr.Contains S ((l.at x).point (tt u)) := by
    intro u hu
    rw [hzrdef]
    refine LegSpec.pieceBall_sound hS l hxs tail.t₁ 1 (t := tt u) ⟨?_, ?_⟩
    · show (tail.t₁ : ℝ) ≤ t₁ + u * (1 - t₁); nlinarith [hu.1]
    · show t₁ + u * (1 - t₁) ≤ ((1 : ℚ) : ℝ); push_cast; nlinarith [hu.2]
  obtain ⟨hlead, hden⟩ := EndChart.valid_spec2 hv hwd
  set l' : Leg := (l.at x).restrictTo t₁ 1 with hl'
  have hint : l'.interior = Set.Ioo 0 1 := rfl
  have hvel : l'.velocity = (l.at x).point 1 - (l.at x).point t₁ := rfl
  have hpt : ∀ u : ℝ, l'.point u = (l.at x).point (tt u) := by
    intro u
    have e1 : l'.point u = (l.at x).point t₁ + u * ((l.at x).point 1 - (l.at x).point t₁) := rfl
    rw [e1, Leg.point_eq (l.at x) t₁, Leg.point_eq (l.at x) 1, Leg.point_eq (l.at x) (tt u)]
    simp only [tt]; push_cast; ring
  let y : ℝ → ℂ := fun u => yc (tt u)
  have httc : Continuous tt := by simp only [tt]; fun_prop
  have hyc' : ContinuousOn y (Set.Ioo 0 1) := hyc.comp httc.continuousOn httI
  have hden0 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, f.secondDerivative.den.eval x (l'.point u) (y u) ≠ 0 := by
    intro u hu
    obtain ⟨τ, hτ, hτ0, hzt, -, w, hw, hwq, hyw⟩ := hform (tt u) (httI u hu)
    have hdiff : ch.differential f.secondDerivative = f.secondDerivative := by
      simp [EndChart.differential, hZ, hY]
    have hbd : (((ch.differential f.secondDerivative).den.blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.eval x τ w) ≠ 0 :=
      FBall.ne0_sound hS (CurvePoly.evalBall_sound hS _ hxs hτ hw) hden
    have hb := CurvePoly.blowUp_eval_proved (ch.differential f.secondDerivative).den ch.a ch.kap ch.y0 ch.e
      ch.k x τ w hτ0
    rw [hdiff] at hb hbd
    have hy' : y u = cpt x ch.y0 + τ ^ ch.k * w := hyw
    rw [hpt, hy']
    have hz' : (l.at x).point (tt u) = cpt x ch.a + cpt x ch.kap * τ ^ ch.e := hzt
    rw [hz']
    intro h0
    apply mul_ne_zero (pow_ne_zero (n := (((f.secondDerivative.den).blowUp ch.a ch.kap ch.y0 ch.e ch.k).2)) hτ0) hbd
    rw [hb]
    exact h0
  have hpc : ContinuousOn (fun u => ((l.at x).point (tt u), y u)) (Set.Ioo 0 1) :=
    (((l.at x).continuous_point.comp httc).continuousOn).prodMk hyc'
  have hnum_c : ContinuousOn (fun u => f.secondDerivative.num.eval x (l'.point u) (y u)) (Set.Ioo 0 1) := by
    have h := (f.secondDerivative.num.continuous_eval x).comp_continuousOn hpc
    refine h.congr (fun u _ => ?_)
    simp only [Function.comp, hpt]
  have hden_c : ContinuousOn (fun u => f.secondDerivative.den.eval x (l'.point u) (y u)) (Set.Ioo 0 1) := by
    have h := (f.secondDerivative.den.continuous_eval x).comp_continuousOn hpc
    refine h.congr (fun u _ => ?_)
    simp only [Function.comp, hpt]
  have hg1 : ContinuousOn (fun u => f.secondDerivative.value x (l'.point u) (y u) * l'.velocity)
      (Set.Ioo 0 1) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    exact hnum_c.div hden_c hden0
  let value : ℝ → ℂ := fun u => ∫ w in (1 / 2 : ℝ)..u,
    f.secondDerivative.value x (l'.point w) (y w) * l'.velocity
  have hvalue : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt value (f.secondDerivative.value x (l'.point u) (y u) * l'.velocity) u :=
    fun u hu => hasDerivAt_primitive_Ioo hg1 hu
  have hvc : ContinuousOn value (Set.Ioo 0 1) := fun u hu =>
    (hvalue u hu).continuousAt.continuousWithinAt
  have hg2 : ContinuousOn (fun u => value u * l'.velocity) (Set.Ioo 0 1) := hvc.mul continuousOn_const
  let phase : ℝ → ℂ := fun u => ∫ w in (1 / 2 : ℝ)..u, value w * l'.velocity
  refine ⟨⟨y, value, phase⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hint]; exact hyc'
  · intro u hu
    rw [hint] at hu
    refine ⟨?_, ?_, ?_, hden0 u hu⟩
    · show f.poly.eval x (l'.point u) (yc (tt u)) = 0
      rw [hpt]; exact hroot (tt u) (httI u hu)
    · show (f.poly.pder .y).eval x (l'.point u) (yc (tt u)) ≠ 0
      rw [hpt]; exact hsimpl (tt u) (httI u hu)
    · rw [hpt]
      exact FBall.ne0_sound hS (cpolyEvalBall_sound hS _ hxs (hzin u hu)) hlead
  · intro u hu
    rw [hint] at hu
    exact hvalue u hu
  · intro u hu
    rw [hint] at hu
    exact hasDerivAt_primitive_Ioo hg2 hu

/-! ## Laurent models and the tail integral (D065-D067, T9, T32) -/

/-- The tail enclosure `(integral, F'(end), F(end))` of one differential (D066, 6 Dec redesign): `none` unless the
chart is valid. The integrand is `F''`; the finite part is the ball formula of `tailFPBall` from the balls of the
EXACT Taylor coefficients of the chart branch (`rootStep`) and of the body `τ^extra · eκ · bn/bd` (BSeries
`evalBS`, `inv?`, `mul`, `shift`, `scale`), with the Cauchy remainder radius `tailErrRad` (disc `|τ| ≤ R`, `R > 2|τ*|`).
`F'(end)`, `F(end)` are not computed (`zero`: only the last leg's integral is used). -/
def tailEnclosure? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n) (_d : ClosedFormDifferential)
    (cert : PrincipalCert n) : Option (FBall × FBall × FBall) :=
  if ch.valid S st f xs cert tail zr tauS then
    (ch.wDisc? S st f xs tail tauS).bind fun W =>
    let Zτ := tauDisc tauS
    let Q := ((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1
    let Rc := ch.differential f.secondDerivative
    let bn := Rc.num.blowUp ch.a ch.kap ch.y0 ch.e ch.k
    let bd := Rc.den.blowUp ch.a ch.kap ch.y0 ch.e ch.k
    let m0 : ℤ := (bn.2 : ℤ) + (ch.e : ℤ) - 1 - (bd.2 : ℤ)
    let q : ℕ := (-m0).toNat
    let extra : ℕ := (m0 + q).toNat
    let K : ℕ := q + st.taylorTerms + 1
    (FBall.inv? S ((Q.pder .y).evalBall S xs FBall.zero W)).bind fun idB =>
    let Y := BSeries.padTo K (BSeries.rootStep S (coefSeries S Q xs K) Q.deg K W idB K)
    let Nb := BSeries.evalBS S (coefSeries S bn.1 xs K) bn.1.deg Y
    let Db := BSeries.evalBS S (coefSeries S bd.1 xs K) bd.1.deg Y
    (BSeries.inv? S Db).bind fun Ib =>
    let kb := ch.kap.evalBall S xs
    let Bb := BSeries.scale S (FBall.mulInt (ch.e : Int) kb) (BSeries.shift extra (BSeries.mul S Nb Ib))
    (FBall.inv? S (bd.1.evalBall S xs Zτ W)).bind fun Iball =>
    (FBall.inv? S tauS).bind fun invTau =>
    (FBall.log? S st.newtonIters st.taylorTerms
        (FBall.ofFrac S (1 - tail.t₁).num (1 - tail.t₁).den)).map fun lg =>
      let Rq : ℚ := FBall.normUp S Zτ
      let Mq : ℚ := Rq ^ extra * ch.e * FBall.normUp S kb * FBall.normUp S (bn.1.evalBall S xs Zτ W) *
        FBall.normUp S Iball
      let errRad := tailErrRad S q K Mq Rq (FBall.normUp S tauS)
      (tailFPBall S q K ch.e Bb tauS invTau lg errRad, FBall.zero, FBall.zero)
  else none

/-- T32: `tailEnclosure?` is `some` only for a valid chart. -/
theorem tailEnclosure?_sound {n : ℕ} {S : ℕ} {st : Settings} {f : CurveForm n}
    {xs : Fin n → FBall} {tail : TubePiece}
    {zr tauS : FBall} {ch : EndChart n} {d : ClosedFormDifferential} {cert : PrincipalCert n}
    {r : FBall × FBall × FBall} (h : tailEnclosure? S st f xs tail zr tauS ch d cert = some r) :
    ch.valid S st f xs cert tail zr tauS = true := by
  by_contra hv
  simp [tailEnclosure?, hv] at h

end CatalanCore.Uniform.Decay.Machine
