module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartStart
public import CatalanCore.Uniform.Decay.Machine.Eval.StartSideCheck

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 side: the tracked lift lies on the chart branch of the hand-off disc

`end_chart_form` is `end_limit` with its content: a lift that meets the chart branch at the hand-off (the unique root
of the tube disc) IS the chart branch on the whole tail window `[t₁, 1)`: `y = y₀ + τ^k w` with `τ = r τ*`, `r > 0`,
`w` in the hand-off disc `W` of `wDisc?`, `Q(τ, w) = 0`. The start version is its reflection (`start_chart_form`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology

theorem end_chart_form {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (tail : TubePiece)
    (zr tauS : FBall) (ch : EndChart n) (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hv : ch.valid S st f (b.toBalls S) cert tail zr tauS = true)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioo (tail.t₀ : ℝ) 1))
    (hs : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t)) :
    ∃ (τs : ℂ) (W : FBall), tauS.Contains S τs ∧ τs ≠ 0 ∧
      cpt x ch.kap * τs ^ ch.e = (l.at x).point (tail.t₁ : ℝ) - cpt x ch.a ∧
      ch.wDisc? S st f (b.toBalls S) tail tauS = some W ∧
      ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1, ∃ r : ℝ, 0 < r ∧ ∃ w : ℂ, W.Contains S w ∧
        ((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.eval x ((r : ℂ) * τs) w = 0 ∧
        (l.at x).point t = cpt x ch.a + cpt x ch.kap * ((r : ℂ) * τs) ^ ch.e ∧
        s.y t = cpt x ch.y0 + ((r : ℂ) * τs) ^ ch.k * w := by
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
  have hsimp : ∀ τ ∈ Tset, ∀ w ∈ Wset, Qb.1.eval x τ w = 0 → (Qb.1.pder .y).eval x τ w ≠ 0 :=
    fun τ hτ w hw hq => (krawczykDisc_sound hS hxs hτ hkraw).2 w hw hq
  obtain ⟨yc, hyc, hroot, hsimpl, hform, w1, hw1W, hw1q, hyc1⟩ := chart_branch f.poly Qb.1 x Qb.2 ch.e ch.k
    (by omega) (cpt x ch.a) (cpt x ch.kap) (cpt x ch.y0) hblow hWc hT hsimp hτs0 hseg
    (z := fun t => (l.at x).point t) ht1 hzleg
  have hww : w1 = v := by
    obtain ⟨v₀, -, hu⟩ := hT τs hτsT
    exact (hu w1 ⟨hw1W, hw1q⟩).trans (hu v ⟨hvW, hvq⟩).symm
  have hcz : Continuous fun t : ℝ => (l.at x).point t := (l.at x).continuous_point
  have hsub : Set.Ico (tail.t₁ : ℝ) 1 ⊆ Set.Ioo (tail.t₀ : ℝ) 1 := fun t ht => ⟨lt_of_lt_of_le ht01 ht.1, ht.2⟩
  have hyeq : ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1, yc t = s.y t := by
    refine CurvePoly.branch_eq f.poly x hcz isPreconnected_Ico hyc (hsc.mono hsub) hroot
      (fun t ht => (hs t (hsub ht)).1) hsimpl (t₀ := (tail.t₁ : ℝ)) ⟨le_rfl, ht1⟩ ?_
    rw [hyc1, hsy, hww]
  refine ⟨τs, W, hτsc, hτs0, hτs, hwd, fun t ht => ?_⟩
  obtain ⟨τ, hτT, hτ0, hzt, ⟨r, hr, hτr⟩, w, hw, hwq, hyw⟩ := hform t ht
  refine ⟨r, hr, w, hw, ?_, ?_, ?_⟩
  · rw [← hτr]; exact hwq
  · rw [← hτr]; exact hzt
  · rw [← hyeq t ht, hyw, hτr]

/-! ## The chart root `τ*` is the positive real root -/

/-- A root `s` of a positive real number in the open right half-plane is real (`e ≤ 4`: the other roots have
`Re ≤ 0`). -/
theorem real_of_pow_real_pos {e : ℕ} (he1 : 1 ≤ e) (he4 : e ≤ 4) {t : ℝ} (ht : 0 < t) {s : ℂ}
    (hs : s ^ e = (t : ℂ)) (hre : 0 < s.re) : s.im = 0 := by
  have hr := congrArg Complex.re hs
  have hi := congrArg Complex.im hs
  obtain ⟨a, b⟩ := s
  simp only at hre ⊢
  interval_cases e
  · simpa using hi
  · simp [pow_succ, Complex.mul_re, Complex.mul_im] at hr hi
    have h1 : a * b = 0 := by linarith
    exact (mul_eq_zero.1 h1).resolve_left hre.ne'
  · simp [pow_succ, Complex.mul_re, Complex.mul_im] at hr hi
    by_contra hb
    have h1 : b * (3 * a ^ 2 - b ^ 2) = 0 := by linear_combination hi
    have h2 : 3 * a ^ 2 - b ^ 2 = 0 := (mul_eq_zero.1 h1).resolve_left hb
    have h3 : a * (a ^ 2 - 3 * b ^ 2) = t := by linear_combination hr
    have h4 : b ^ 2 = 3 * a ^ 2 := by linarith
    rw [h4] at h3
    nlinarith [pow_pos hre 3]
  · simp [pow_succ, Complex.mul_re, Complex.mul_im] at hr hi
    by_contra hb
    have h1 : 4 * a * b * (a ^ 2 - b ^ 2) = 0 := by linear_combination hi
    have h2 : a ^ 2 - b ^ 2 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd (mul_eq_zero.1 h) (by
          rintro (h | h)
          · rcases mul_eq_zero.1 h with h | h <;> [norm_num at h; exact hre.ne' h]
          · exact hb h)
      · exact h
    have h3 : a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 = t := by linear_combination hr
    have h4 : b ^ 2 = a ^ 2 := by linarith
    rw [h4] at h3
    nlinarith [pow_pos hre 4]

/-! ## The side clause of a start head: uniqueness and the tracked lift -/

/-- SIDE.md Theorems U and S for a start head whose side check passes. (U) any two admissible lifts of the leg whose
roots tend to `y₀ = cpt x ch.y0` and whose `F'` has the finite part `aF` and the side clause meet: the sheet is
pinned. (S) an admissible lift whose root lies in the head disc over the head piece and whose `F'` converges to `aF`
(the tracked head lift) satisfies the side clause. -/
theorem startSide_head {n S : ℕ} (hS : 0 < S) (c : IntrinsicSolvedCurveData n) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (head : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS)
    (hv : ch.valid S st c.form (b.toBalls S) cert head.rev zr tauS = true)
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ)) (hh1 : (head.t₁ : ℝ) ≤ 1)
    (htube : krawczykDisc S c.form.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true)
    (hok : c.startSideOK S st (b.toBalls S) l ch head.rev tauS = true) (aF : ℂ) :
    (∀ y₁ : ℂ, c.form.SheetAtStart x (l.at x) y₁
      (fun s => HasFinitePartAt s.value aF ∧ s.StartSide aF (c.entrySign x) c.marking.side.sign)) ∧
    (∀ s : SheetLift, c.form.LiftAdmissible x (l.at x) s →
      (∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (s.y t)) →
      Tendsto s.value (nhdsWithin 0 (Set.Ioi 0)) (nhds aF) →
      s.StartSide aF (c.entrySign x) c.marking.side.sign) := by
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨hZ, hY, hshape, hfin, he1, τs0, hτsc0, hτs00, hτs0eq⟩ := EndChart.tauStar?_sound hS hxs htd.2
  obtain ⟨Q, N, Gf, W, hwd, D, hsimple, hnz, hsel, hWpos, he4, hre, hκ0, hκ⟩ :=
    c.startSideOK_sound hS st hxs hv l hok
  have hshape' : l.shape ≠ LegShape.ray := hshape
  have hr1 : (((head.rev.t₁ : ℚ) : ℝ)) = 1 - (head.t₀ : ℝ) := by simp [TubePiece.rev]
  have hv' : (l.at x).velocity = cpt x ch.kap := by
    rw [hκ]
    have hsh0 : (l.at x).shape = l.shape := rfl
    unfold Leg.velocity
    rw [hsh0]
    cases hsh : l.shape
    · rfl
    · exact absurd hsh hshape'
    · rfl
  have hpt : ∀ t : ℝ, (l.at x).point t = cpt x ch.a + cpt x ch.kap * (t : ℂ) := by
    intro t
    rw [Leg.point_eq, hv']
    have : (l.at x).start = cpt x ch.a := hfin
    rw [this]; ring
  have hint : (l.at x).interior = Set.Ioo 0 1 := by
    have hsh0 : (l.at x).shape = l.shape := rfl
    unfold Leg.interior
    rw [hsh0]
    cases hsh : l.shape
    · rfl
    · exact absurd hsh hshape'
    · rfl
  refine ⟨D.sheetAtStart hsimple aF (c.entrySign x) c.marking.side.sign hnz hsel hshape hpt hv', ?_⟩
  intro s hadm hdisc hlim
  have he0 : 0 < ch.e := he1
  obtain ⟨hc, hk, hd, -⟩ := id hadm
  rw [hint] at hc hk hd
  have hsub : Set.Ioo (0 : ℝ) head.t₁ ⊆ Set.Ioo 0 1 := fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hh1⟩
  have h1 : (((head.rev.t₀ : ℚ) : ℝ)) < ((head.rev.t₁ : ℚ) : ℝ) := by
    simp only [TubePiece.rev]; push_cast; linarith
  have h2 : (((head.rev.t₁ : ℚ) : ℝ)) < 1 := by
    simp only [TubePiece.rev]; push_cast; linarith
  obtain ⟨hsc', hs', hdisc'⟩ := startHyps c.form (S := S) (x := x) (l := l) (head := head) hshape' hh01 s (hc.mono hsub)
    (fun t ht => ⟨(hk t (hsub ht)).1, (hk t (hsub ht)).2.1⟩) hdisc
  obtain ⟨τs, W', hτsc, hτs0, hτseq, hwd', hform⟩ := end_chart_form c.form hS st b cert hx l.rev head.rev zr tauS ch
    htd hv h1 h2 htube ⟨fun u => s.y (1 - u), fun _ => 0, fun _ => 0⟩ hsc' hs' hdisc'
  have hWW : W' = W := Option.some.inj (hwd'.symm.trans hwd)
  rw [hWW] at hform
  -- `τ*` is the positive real root of `head.t₀`
  have hτpow : τs ^ ch.e = (head.t₀ : ℂ) := by
    have e1 : ((l.rev).at x).point (((head.rev.t₁ : ℚ) : ℝ)) = (l.at x).point (head.t₀ : ℝ) := by
      rw [LegSpec.rev_point hshape', hr1]; congr 1; ring
    rw [e1, hpt] at hτseq
    have : cpt x ch.kap * τs ^ ch.e = cpt x ch.kap * (head.t₀ : ℂ) := by rw [hτseq]; push_cast; ring
    exact mul_left_cancel₀ hκ0 this
  have hτim : τs.im = 0 := real_of_pow_real_pos he1 he4 (t := (head.t₀ : ℝ)) hh0
    (by rw [hτpow]; push_cast; rfl) (hre τs hτsc)
  have hτr : τs = ((τs.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hτim])
  have hτrpos : 0 < τs.re := hre τs hτsc
  -- the chart form of `s` over `(0, t₀)`
  have hform' : ∀ t ∈ Set.Ioo (0 : ℝ) head.t₀, W.Contains S ((s.y t - cpt x ch.y0) / ((tauOf ch.e t : ℝ) : ℂ) ^ ch.k) := by
    intro t ht
    have hu : 1 - t ∈ Set.Ico (((head.rev.t₁ : ℚ) : ℝ)) 1 := by
      rw [hr1]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨r, hr, w, hwW, hwq, hz, hy⟩ := hform (1 - t) hu
    rw [LegSpec.rev_point hshape', sub_sub_cancel, hpt] at hz
    have hrt : ((r : ℂ) * τs) ^ ch.e = (t : ℂ) := by
      have : cpt x ch.kap * ((r : ℂ) * τs) ^ ch.e = cpt x ch.kap * (t : ℂ) := by linear_combination -hz
      exact mul_left_cancel₀ hκ0 this
    set ρ : ℝ := r * τs.re with hρ
    have hρpos : 0 < ρ := mul_pos hr hτrpos
    have hρc : ((r : ℂ) * τs) = (ρ : ℂ) := by rw [hρ]; push_cast; rw [← hτr]
    have hρe : ρ ^ ch.e = t := by
      rw [hρc] at hrt; exact_mod_cast hrt
    have htau : tauOf ch.e t = ρ := by
      have h3 := tauOf_pow he0 ht.1.le
      exact (pow_left_inj₀ (tauOf_pos ch.e ht.1).le hρpos.le he0.ne').1 (h3.trans hρe.symm)
    have hy' : s.y t = cpt x ch.y0 + (ρ : ℂ) ^ ch.k * w := by
      have := hy
      simp only [sub_sub_cancel] at this
      rw [hρc] at this
      exact this
    have hρk : (ρ : ℂ) ^ ch.k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hρpos.ne')
    rw [htau, hy']
    have : ((ρ : ℂ) ^ ch.k * w) / (ρ : ℂ) ^ ch.k = w := by field_simp
    rw [add_sub_cancel_left, this]
    exact hwW
  -- the branch of the lift
  obtain ⟨w₀, hw₀, -, hlimw, C, hC, hexp⟩ := D.branch one_pos hc
    (fun t ht => by rw [← hpt t]; exact (hk t ht).1)
    (fun t ht => by have := hd t ht; rwa [hpt t, hv'] at this)
  have hCa : C = aF := tendsto_nhds_unique hC hlim
  have hWclosed : IsClosed {w : ℂ | W.Contains S w} := by
    have : {y : ℂ | W.Contains S y} = Metric.closedBall (W.cen S) ((W.rad : ℝ) / S) := by
      ext y; simp [FBall.Contains, Metric.mem_closedBall, dist_eq_norm]
    rw [this]; exact Metric.isClosed_closedBall
  have hW0 : W.Contains S w₀ := by
    refine hWclosed.mem_of_tendsto hlimw ?_
    filter_upwards [Ioo_mem_nhdsGT hh0] with t ht using hform' t ht
  have hpos := hWpos w₀ hw₀ hW0
  have hτ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < tauOf ch.e t := by
    filter_upwards [self_mem_nhdsWithin] with t ht using tauOf_pos ch.e ht
  rw [hCa] at hexp
  exact (SheetLift.startSide_of_expansion (ε := c.entrySign x) (σ := c.marking.side.sign) hτ hexp).1 hpos

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.end_chart_form
#print axioms CatalanCore.Uniform.Decay.Machine.startSide_head
