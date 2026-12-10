module

public import CatalanCore.Uniform.Decay.Machine.Period.StartSide
public import CatalanCore.Uniform.Decay.Machine.Eval.Chart

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 side: the computed check `startSideOK` and its soundness (SIDE.md 2.4, 3)

For a start head (the reversed chart `ch` on the reversed head piece `tail`), the check computes, over the root cover
of `Q(0, ·)` (the `τ = 0` blow-up polynomial of the chart, nominal degree), the balls of
`g_j = e κ' N(0, w_j) / D(0, w_j)` (`N`, `D` the blown-up numerator and denominator of `F''`), and requires: exact
order `o₂ = o₁ + (e - 1)`; `D` away from `0` on every root disc; the entry sign `ε` of the start constant; and the
sign `ε σ Im g` positive on the hand-off disc `W` (`wDisc?`) and negative on every other disc. Soundness gives the
hypotheses of `StartChartData.sheetAtStart` (uniqueness) and the sign of the selected root.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology

/-! ## Imaginary-sign tests of a ball -/

namespace Eval.FBall

def imPos (b : FBall) : Bool := decide ((b.rad : ℤ) < b.im)
def imNeg (b : FBall) : Bool := decide ((b.rad : ℤ) < -b.im)

theorem imPos_sound {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (hz : b.Contains S z) (h : b.imPos = true) :
    0 < z.im := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 : (b.rad : ℝ) < b.im := by exact_mod_cast of_decide_eq_true h
  unfold Contains at hz
  have h2 := (Complex.abs_im_le_norm (z - b.cen S)).trans hz
  have h3 : (z - b.cen S).im = z.im - (b.im : ℝ) / S := by simp [cen]
  rw [h3, abs_le] at h2
  have : 0 < (b.im : ℝ) / S - (b.rad : ℝ) / S := by
    rw [← sub_div]; exact div_pos (by linarith) hS'
  linarith [h2.1]

theorem imNeg_sound {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (hz : b.Contains S z) (h : b.imNeg = true) :
    z.im < 0 := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 : (b.rad : ℝ) < -(b.im : ℝ) := by exact_mod_cast of_decide_eq_true h
  unfold Contains at hz
  have h2 := (Complex.abs_im_le_norm (z - b.cen S)).trans hz
  have h3 : (z - b.cen S).im = z.im - (b.im : ℝ) / S := by simp [cen]
  rw [h3, abs_le] at h2
  have : 0 < -((b.im : ℝ) / S) - (b.rad : ℝ) / S := by
    rw [← neg_div, ← sub_div]; exact div_pos (by linarith) hS'
  linarith [h2.2]

def rePos (b : FBall) : Bool := decide ((b.rad : ℤ) < b.re)

theorem rePos_sound {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (hz : b.Contains S z) (h : b.rePos = true) :
    0 < z.re := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 : (b.rad : ℝ) < b.re := by exact_mod_cast of_decide_eq_true h
  unfold Contains at hz
  have h2 := (Complex.abs_re_le_norm (z - b.cen S)).trans hz
  have h3 : (z - b.cen S).re = z.re - (b.re : ℝ) / S := by simp [cen]
  rw [h3, abs_le] at h2
  have : 0 < (b.re : ℝ) / S - (b.rad : ℝ) / S := by
    rw [← sub_div]; exact div_pos (by linarith) hS'
  linarith [h2.1]

/-- `0 < s · Im z` for the integer sign `s = ±1`. -/
def signPos (s : ℤ) (b : FBall) : Bool := if s = 1 then b.imPos else b.imNeg

/-- `s · Im z < 0` for the integer sign `s = ±1`. -/
def signNeg (s : ℤ) (b : FBall) : Bool := if s = 1 then b.imNeg else b.imPos

theorem signPos_sound {S : ℕ} (hS : 0 < S) {s : ℤ} (hs : s = 1 ∨ s = -1) {b : FBall} {z : ℂ}
    (hz : b.Contains S z) (h : b.signPos s = true) : 0 < (s : ℝ) * z.im := by
  rcases hs with rfl | rfl
  · simp only [signPos, if_true] at h
    simpa using imPos_sound hS hz h
  · simp only [signPos] at h
    norm_num at h
    have := imNeg_sound hS hz h
    simp only [Int.cast_neg, Int.cast_one]
    linarith

theorem signNeg_sound {S : ℕ} (hS : 0 < S) {s : ℤ} (hs : s = 1 ∨ s = -1) {b : FBall} {z : ℂ}
    (hz : b.Contains S z) (h : b.signNeg s = true) : (s : ℝ) * z.im < 0 := by
  rcases hs with rfl | rfl
  · simp only [signNeg, if_true] at h
    simpa using imNeg_sound hS hz h
  · simp only [signNeg] at h
    norm_num at h
    have := imPos_sound hS hz h
    simp only [Int.cast_neg, Int.cast_one]
    linarith

end Eval.FBall

/-! ## The entry sign of the start constant -/

/-- `ε`: `+1` when `F'(start)` is real (`Im ≡ 0`, no `π` part), `-1` when it is `iπ`-shifted (`Im ≡ 0` in the
closed form, `piIm ≠ 0`); `none` otherwise (a start constant whose imaginary closed form is not identically zero is
not certified here). -/
def IntrinsicSolvedCurveData.entryEps? {n : ℕ} (c : IntrinsicSolvedCurveData n) : Option ℤ :=
  if (⟨[], c.form.derivativeConstant.expr.imagPart⟩ : ClosedFormComplexExpr n).eqCheck ⟨[], []⟩ = true then
    some (if c.form.derivativeConstant.piIm = 0 then 1 else -1)
  else none

theorem IntrinsicSolvedCurveData.entryEps?_sound {n : ℕ} {c : IntrinsicSolvedCurveData n} {ε : ℤ}
    (h : c.entryEps? = some ε) (x : Fin n → ℝ) : (ε = 1 ∨ ε = -1) ∧ c.entrySign x = (ε : ℝ) := by
  unfold IntrinsicSolvedCurveData.entryEps? at h
  split_ifs at h with hc hpi
  all_goals
    have h0 := ClosedFormComplexExpr.eqCheck_sound hc x
    have him : sturmScalarValue x c.form.derivativeConstant.expr.imagPart = 0 := by
      have := congrArg Complex.im h0
      simpa [cpt, sturmScalarValue, CandidatePolynomial.eval] using this
    have hIm : (c.startFprime x).im = (c.form.derivativeConstant.piIm : ℝ) * Real.pi := by
      simp [IntrinsicSolvedCurveData.startFprime, ConstantSpec.value, cpt, him, Complex.mul_im, Complex.add_im]
  · obtain rfl := Option.some.inj h
    refine ⟨Or.inl rfl, ?_⟩
    have : (c.startFprime x).im = 0 := by rw [hIm, hpi]; simp
    simp [IntrinsicSolvedCurveData.entrySign, this]
  · obtain rfl := Option.some.inj h
    refine ⟨Or.inr rfl, ?_⟩
    have hq : ((c.form.derivativeConstant.piIm : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hpi
    have hne : (c.startFprime x).im ≠ 0 := by
      rw [hIm]; exact mul_ne_zero hq Real.pi_pos.ne'
    simp [IntrinsicSolvedCurveData.entrySign, hne]

/-! ## The blown-up polynomials at `τ = 0` -/

theorem CurvePoly.atTauZero_eval {n : ℕ} (Q : CurvePoly n) (x : Fin n → ℝ) (z w : ℂ) :
    Q.atTauZero.eval x z w = Q.eval x 0 w := by
  unfold CurvePoly.atTauZero CurvePoly.eval
  exact Finset.sum_congr rfl fun k _ => by rw [cpolyAt_zCoeff_zero]

theorem CurvePoly.atTauZero_lead {n : ℕ} (Q : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt Q.atTauZero.lead x z = cpolyAt Q.lead x 0 := by
  unfold CurvePoly.atTauZero CurvePoly.lead
  exact cpolyAt_zCoeff_zero _ x z

theorem CurvePoly.atTauZero_pder_eval {n : ℕ} (Q : CurvePoly n) (x : Fin n → ℝ) (z w : ℂ) :
    (Q.atTauZero.pder .y).eval x z w = (Q.pder .y).eval x 0 w := by
  unfold CurvePoly.eval
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : (k : ℕ) < Q.deg
  · simp [CurvePoly.pder, CurvePoly.atTauZero, hk, cpolyAt_smulQ, cpolyAt_zCoeff_zero]
  · simp [CurvePoly.pder, CurvePoly.atTauZero, hk, cpolyAt_zero]

/-! ## The direction of the leg -/

theorem eval_append_real {σ : Type} [Fintype σ] (value : σ → ℝ) (p q : CandidatePolynomial σ) :
    CandidatePolynomial.eval (Rat.castHom ℝ) value (p ++ q) =
      CandidatePolynomial.eval (Rat.castHom ℝ) value p + CandidatePolynomial.eval (Rat.castHom ℝ) value q := by
  simp [CandidatePolynomial.eval]

theorem eval_neg_real {σ : Type} [Fintype σ] (value : σ → ℝ) (p : CandidatePolynomial σ) :
    CandidatePolynomial.eval (Rat.castHom ℝ) value (CandidatePolynomial.neg p) =
      -CandidatePolynomial.eval (Rat.castHom ℝ) value p := by
  induction p with
  | nil => simp [CandidatePolynomial.neg, CandidatePolynomial.eval]
  | cons t p ih =>
      change CandidatePolynomial.evalMonomial (Rat.castHom ℝ) value ⟨-t.coeff, t.powers⟩ +
        CandidatePolynomial.eval (Rat.castHom ℝ) value (CandidatePolynomial.neg p) =
        -(CandidatePolynomial.evalMonomial (Rat.castHom ℝ) value t +
          CandidatePolynomial.eval (Rat.castHom ℝ) value p)
      rw [ih]
      simp [CandidatePolynomial.evalMonomial, add_comm]

/-- The closed form `finish - start` (the direction `κ'` of the chart of the start of a leg). -/
def LegSpec.dirExpr {n : ℕ} (l : LegSpec n) : ClosedFormComplexExpr n :=
  ⟨l.finish.realPart ++ CandidatePolynomial.neg l.start.realPart,
    l.finish.imagPart ++ CandidatePolynomial.neg l.start.imagPart⟩

theorem LegSpec.cpt_dirExpr {n : ℕ} (l : LegSpec n) (x : Fin n → ℝ) :
    cpt x l.dirExpr = cpt x l.finish - cpt x l.start := by
  apply Complex.ext
  · simp [cpt, LegSpec.dirExpr, sturmScalarValue, eval_append_real, eval_neg_real, sub_eq_add_neg]
  · simp [cpt, LegSpec.dirExpr, sturmScalarValue, eval_append_real, eval_neg_real, sub_eq_add_neg]

/-! ## The check -/

/-- Componentwise equality of balls. -/
def fballEqB (a b : FBall) : Bool := decide (a.re = b.re ∧ a.im = b.im ∧ a.rad = b.rad)

theorem fballEqB_eq {a b : FBall} (h : fballEqB a b = true) : a = b := by
  unfold fballEqB at h
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
  cases a; cases b; simp_all

/-- The side check of a start head (SIDE.md 2.4). `tail` is the REVERSED head piece, `ch` the reversed chart (the
datum `EndChart.valid` reads): over the root cover of `Q(0, ·)` it requires the exact order `o₂ = o₁ + (e - 1)`, the
denominator away from `0`, and `ε σ Im g_j` positive on the hand-off disc `W` of `wDisc?` and negative on every
other disc. -/
def IntrinsicSolvedCurveData.startSideOK {n : ℕ} (c : IntrinsicSolvedCurveData n) (S : ℕ) (st : Settings)
    (xs : Fin n → FBall) (l : LegSpec n) (ch : EndChart n) (tail : TubePiece) (tauS : FBall) : Bool :=
  match ch.wDisc? S st c.form xs tail tauS, c.entryEps? with
  | some W, some ε =>
    let Q0 := ((ch.curve c.form.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.atTauZero
    let rc := RootCover.generate S st Q0 xs FBall.zero
    let Nb := (ch.differential c.form.secondDerivative).num.blowUp ch.a ch.kap ch.y0 ch.e ch.k
    let Db := (ch.differential c.form.secondDerivative).den.blowUp ch.a ch.kap ch.y0 ch.e ch.k
    let s : ℤ := ε * (match c.marking.side with | .upper => 1 | .lower => -1)
    let eκ := FBall.mul S (FBall.ofInt S (ch.e : ℤ)) (ch.kap.evalBall S xs)
    decide (Db.2 = Nb.2 + (ch.e - 1)) && decide (ch.e ≤ 3) && tauS.rePos && (ch.kap.evalBall S xs).ne0 &&
      l.dirExpr.eqCheck ch.kap &&
      (List.finRange Q0.deg).all fun i =>
        match FBall.div? S (Nb.1.evalBall S xs FBall.zero (rc.discs i))
            (Db.1.evalBall S xs FBall.zero (rc.discs i)) with
        | none => false
        | some q =>
          if fballEqB (rc.discs i) W then (FBall.mul S eκ q).signPos s else (FBall.mul S eκ q).signNeg s
  | _, _ => false

/-! ## Soundness -/

theorem EndChart.wDisc?_cover {n S : ℕ} {st : Settings} {ch : EndChart n} {f : CurveForm n} {xs : Fin n → FBall}
    {tail : TubePiece} {tauS W : FBall} (h : ch.wDisc? S st f xs tail tauS = some W) :
    (RootCover.generate S st ((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.atTauZero xs FBall.zero).check S
      ((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.atTauZero xs FBall.zero = true ∧
    ∃ i : Fin ((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.atTauZero.deg,
      (RootCover.generate S st ((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.atTauZero xs
        FBall.zero).discs i = W := by
  unfold EndChart.wDisc? at h
  simp only at h
  split_ifs at h with hc
  · refine ⟨hc, ?_⟩
    obtain ⟨i, -, hi⟩ := Option.map_eq_some_iff.1 h
    exact ⟨i, hi⟩

theorem IntrinsicSolvedCurveData.startSideOK_sound {n S : ℕ} (hS : 0 < S) (c : IntrinsicSolvedCurveData n)
    (st : Settings) {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j))
    {ch : EndChart n} {tail : TubePiece} {tauS zr : FBall} {cert : PrincipalCert n}
    (hv : ch.valid S st c.form xs cert tail zr tauS = true)
    (l : LegSpec n) (h : c.startSideOK S st xs l ch tail tauS = true) :
    ∃ (Q : CurvePoly n) (N : ℕ) (Gf : ℂ → ℂ → ℂ) (W : FBall),
      ch.wDisc? S st c.form xs tail tauS = some W ∧
      StartChartData c.form.poly Q x N ch.e ch.k (cpt x ch.a) (cpt x ch.kap) (cpt x ch.y0)
        (fun z y => c.form.secondDerivative.value x z y) Gf ∧
      (∀ w, Q.eval x 0 w = 0 → (Q.pder .y).eval x 0 w ≠ 0) ∧
      (∀ w, Q.eval x 0 w = 0 → c.entrySign x * c.marking.side.sign * (Gf 0 w).im ≠ 0) ∧
      (∀ w₁ w₂, Q.eval x 0 w₁ = 0 → Q.eval x 0 w₂ = 0 → 0 < c.entrySign x * c.marking.side.sign * (Gf 0 w₁).im →
        0 < c.entrySign x * c.marking.side.sign * (Gf 0 w₂).im → w₁ = w₂) ∧
      (∀ w, Q.eval x 0 w = 0 → W.Contains S w → 0 < c.entrySign x * c.marking.side.sign * (Gf 0 w).im) ∧
      (ch.e ≤ 4 ∧ (∀ τs, tauS.Contains S τs → 0 < τs.re) ∧ cpt x ch.kap ≠ 0 ∧
        cpt x ch.kap = cpt x l.finish - cpt x l.start) := by
  obtain ⟨W, hwd, hZ, hY, he, -, -, -⟩ := EndChart.valid_spec hv
  have hPc : ch.curve c.form.poly = c.form.poly := by simp [EndChart.curve, hZ, hY]
  have hdiff : ch.differential c.form.secondDerivative = c.form.secondDerivative := by
    simp [EndChart.differential, hZ, hY]
  rcases hε : c.entryEps? with _ | ε
  · unfold IntrinsicSolvedCurveData.startSideOK at h
    simp only [hwd, hε] at h
    simp at h
  obtain ⟨hε1, hεs⟩ := IntrinsicSolvedCurveData.entryEps?_sound hε x
  unfold IntrinsicSolvedCurveData.startSideOK at h
  simp only [hwd, hε] at h
  rw [hdiff] at h
  have hPe : ∀ z y : ℂ, (ch.curve c.form.poly).eval x z y = c.form.poly.eval x z y := fun z y => by rw [hPc]
  set Qb := (ch.curve c.form.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k with hQb
  set Nb := c.form.secondDerivative.num.blowUp ch.a ch.kap ch.y0 ch.e ch.k with hNb
  set Db := c.form.secondDerivative.den.blowUp ch.a ch.kap ch.y0 ch.e ch.k with hDb
  set Q0 := Qb.1.atTauZero with hQ0
  set rc := RootCover.generate S st Q0 xs FBall.zero with hrc
  have hchk : rc.check S Q0 xs FBall.zero = true := (EndChart.wDisc?_cover hwd).1
  obtain ⟨jW, hjW⟩ : ∃ jW : Fin Q0.deg, rc.discs jW = W := by
    obtain ⟨-, j, hj⟩ := EndChart.wDisc?_cover hwd
    exact ⟨j, hj⟩
  set sg : ℤ := ε * (match c.marking.side with | .upper => 1 | .lower => -1) with hsg
  have hsg1 : sg = 1 ∨ sg = -1 := by
    cases hside : c.marking.side <;> rcases hε1 with rfl | rfl <;> simp [hsg, hside]
  have hsgR : (sg : ℝ) = c.entrySign x * c.marking.side.sign := by
    rw [hεs]; cases hside : c.marking.side <;> simp [hsg, Side.sign, hside]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_true_left] at h
  obtain ⟨⟨⟨⟨⟨hord, he4⟩, hre⟩, hkne⟩, hdir⟩, hall⟩ := h
  have hx0 : FBall.zero.Contains S (0 : ℂ) := FBall.zero_sound S
  obtain ⟨r, hr, huniq, hinj, hcov⟩ := RootCover.exists_roots hS hxs hx0 hchk
  have hsimp0 := fun i y hy hy0 => RootCover.check_simple hS hxs hx0 hchk i y hy hy0
  set eκ := FBall.mul S (FBall.ofInt S (ch.e : ℤ)) (ch.kap.evalBall S xs) with heκ
  set Gf : ℂ → ℂ → ℂ := fun τ w => ((ch.e : ℂ) * cpt x ch.kap) * (Nb.1.eval x τ w / Db.1.eval x τ w) with hGf
  have hrootQ : ∀ w, Qb.1.eval x 0 w = 0 ↔ Q0.eval x 0 w = 0 := fun w => by
    rw [hQ0, CurvePoly.atTauZero_eval]
  -- the sign of `Gf` at a root of a disc
  have hgball : ∀ (i : Fin Q0.deg) (w : ℂ), (rc.discs i).Contains S w → Q0.eval x 0 w = 0 →
      ((fballEqB (rc.discs i) W = true → 0 < (sg : ℝ) * (Gf 0 w).im) ∧
        (fballEqB (rc.discs i) W = false → (sg : ℝ) * (Gf 0 w).im < 0)) ∧ Db.1.eval x 0 w ≠ 0 := by
    intro i w hw hq
    have hi := hall i
    have hN : (Nb.1.evalBall S xs FBall.zero (rc.discs i)).Contains S (Nb.1.eval x 0 w) :=
      CurvePoly.evalBall_sound hS Nb.1 hxs hx0 hw
    have hD : (Db.1.evalBall S xs FBall.zero (rc.discs i)).Contains S (Db.1.eval x 0 w) :=
      CurvePoly.evalBall_sound hS Db.1 hxs hx0 hw
    cases hdv : FBall.div? S (Nb.1.evalBall S xs FBall.zero (rc.discs i)) (Db.1.evalBall S xs FBall.zero (rc.discs i)) with
    | none => rw [hdv] at hi; simp at hi
    | some q =>
      rw [hdv] at hi
      obtain ⟨hD0, hq'⟩ := FBall.div?_sound hS hN hD hdv
      have hg : (FBall.mul S eκ q).Contains S (Gf 0 w) := by
        have h1 := FBall.mul_sound hS (FBall.mul_sound hS (FBall.ofInt_sound hS (ch.e : ℤ))
          (cexprEvalBall_sound hS hxs ch.kap)) hq'
        simpa [hGf, Int.cast_natCast] using h1
      refine ⟨⟨fun hEq => ?_, fun hEq => ?_⟩, hD0⟩
      · rw [hEq] at hi
        exact FBall.signPos_sound hS hsg1 hg (by simpa using hi)
      · rw [hEq] at hi
        exact FBall.signNeg_sound hS hsg1 hg (by simpa using hi)
  have hdiscOf : ∀ w, Qb.1.eval x 0 w = 0 → ∃ i, (rc.discs i).Contains S w :=
    fun w hw => hcov w ((hrootQ w).1 hw)
  have hlead : cpolyAt Qb.1.lead x 0 ≠ 0 := by
    have h1 := hchk
    unfold RootCover.check at h1
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨hl, -⟩, -⟩ := h1
    have h2 : cpolyAt Q0.lead x 0 ≠ 0 := FBall.ne0_sound hS (cpolyEvalBall_sound hS Q0.lead hxs hx0) hl
    have e : cpolyAt Q0.lead x 0 = cpolyAt Qb.1.lead x 0 := CurvePoly.atTauZero_lead Qb.1 x 0
    rwa [e] at h2
  refine ⟨Qb.1, Qb.2, Gf, W, hwd, ⟨he, ?_, hlead, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ w hτ
    have h1 := CurvePoly.blowUp_eval_proved (ch.curve c.form.poly) ch.a ch.kap ch.y0 ch.e ch.k x τ w hτ
    rw [hPe] at h1
    exact h1
  · intro τ w hτ
    have hn : τ ^ Nb.2 * Nb.1.eval x τ w = c.form.secondDerivative.num.eval x (cpt x ch.a + cpt x ch.kap * τ ^ ch.e)
        (cpt x ch.y0 + τ ^ ch.k * w) := CurvePoly.blowUp_eval_proved c.form.secondDerivative.num ch.a ch.kap ch.y0
        ch.e ch.k x τ w hτ
    have hd : τ ^ Db.2 * Db.1.eval x τ w = c.form.secondDerivative.den.eval x (cpt x ch.a + cpt x ch.kap * τ ^ ch.e)
        (cpt x ch.y0 + τ ^ ch.k * w) := CurvePoly.blowUp_eval_proved c.form.secondDerivative.den ch.a ch.kap ch.y0
        ch.e ch.k x τ w hτ
    show c.form.secondDerivative.num.eval x (cpt x ch.a + cpt x ch.kap * τ ^ ch.e) (cpt x ch.y0 + τ ^ ch.k * w) /
        c.form.secondDerivative.den.eval x (cpt x ch.a + cpt x ch.kap * τ ^ ch.e) (cpt x ch.y0 + τ ^ ch.k * w) *
        ((ch.e : ℂ) * cpt x ch.kap * τ ^ (ch.e - 1)) = Gf τ w
    rw [← hn, ← hd, hord, pow_add]
    by_cases hD : Db.1.eval x τ w = 0
    · simp [hGf, hD]
    · simp only [hGf]
      field_simp
  · intro w hw
    obtain ⟨i, hi⟩ := hdiscOf w hw
    have hDne := (hgball i w hi ((hrootQ w).1 hw)).2
    exact continuousAt_const.mul (((Nb.1.continuous_eval x).continuousAt (x := ((0 : ℂ), w))).div
      ((Db.1.continuous_eval x).continuousAt (x := ((0 : ℂ), w))) hDne)
  · intro w hw
    obtain ⟨i, hi⟩ := hdiscOf w hw
    have h1 := hsimp0 i w hi ((hrootQ w).1 hw)
    have e : (Q0.pder .y).eval x 0 w = (Qb.1.pder .y).eval x 0 w := CurvePoly.atTauZero_pder_eval Qb.1 x 0 w
    rwa [e] at h1
  · intro w hw
    obtain ⟨i, hi⟩ := hdiscOf w hw
    have hg := (hgball i w hi ((hrootQ w).1 hw)).1
    rw [← hsgR]
    rcases hb : fballEqB (rc.discs i) W with _ | _
    · exact (hg.2 hb).ne
    · exact (hg.1 hb).ne'
  · intro w₁ w₂ hw₁ hw₂ hp₁ hp₂
    rw [← hsgR] at hp₁ hp₂
    obtain ⟨i₁, hi₁⟩ := hdiscOf w₁ hw₁
    obtain ⟨i₂, hi₂⟩ := hdiscOf w₂ hw₂
    have hE₁ : fballEqB (rc.discs i₁) W = true := by
      rcases hb : fballEqB (rc.discs i₁) W with _ | _
      · exact absurd ((hgball i₁ w₁ hi₁ ((hrootQ w₁).1 hw₁)).1.2 hb) (not_lt.2 hp₁.le)
      · rfl
    have hE₂ : fballEqB (rc.discs i₂) W = true := by
      rcases hb : fballEqB (rc.discs i₂) W with _ | _
      · exact absurd ((hgball i₂ w₂ hi₂ ((hrootQ w₂).1 hw₂)).1.2 hb) (not_lt.2 hp₂.le)
      · rfl
    have e₁ := fballEqB_eq hE₁
    have e₂ := fballEqB_eq hE₂
    have hi₁' : (rc.discs i₂).Contains S w₁ := by rw [e₂, ← e₁]; exact hi₁
    exact (huniq i₂ w₁ hi₁' ((hrootQ w₁).1 hw₁)).trans (huniq i₂ w₂ hi₂ ((hrootQ w₂).1 hw₂)).symm
  · intro w hw hWc
    rw [← hsgR]
    obtain ⟨i, hi⟩ := hdiscOf w hw
    have hwj : (rc.discs jW).Contains S w := by rw [hjW]; exact hWc
    have e1 := huniq jW w hwj ((hrootQ w).1 hw)
    have e2 := huniq i w hi ((hrootQ w).1 hw)
    have hij : i = jW := hinj (e2.symm.trans e1)
    have hE : fballEqB (rc.discs i) W = true := by rw [hij, hjW]; simp [fballEqB]
    exact (hgball i w hi ((hrootQ w).1 hw)).1.1 hE
  · refine ⟨le_trans he4 (by norm_num), fun τs hτs => FBall.rePos_sound hS hτs hre, ?_, ?_⟩
    · exact FBall.ne0_sound hS (cexprEvalBall_sound hS hxs ch.kap) hkne
    · rw [← LegSpec.cpt_dirExpr]; exact (ClosedFormComplexExpr.eqCheck_sound hdir x).symm

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.IntrinsicSolvedCurveData.startSideOK_sound
