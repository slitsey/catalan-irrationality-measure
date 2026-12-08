module

public import CatalanCore.Uniform.Decay.Machine.Eval.TrackHead

@[expose] public section

/-!# DF05 start heads: pieces of the lift of a tracked leg with a head

Used by the single lift lemma `legLift_exists` (`Assemble`): pasting of the left (head) and right (chart) glued
roots (`merge_continuousOn`), the limit point of the head root (`head_limit_root`), the hand-off root of a valid
start chart (`handoff_root`), and an exact start chart's place (`endChart_exact`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology MeasureTheory

/-- Pasting a left root on `(0, T]` and a right root on `[a, 1)` that agree on `[a, T]`. -/
theorem merge_continuousOn {yL yR : ℝ → ℂ} {a T : ℝ} (haT : a ≤ T) (hT1 : T < 1)
    (hL : ContinuousOn yL (Set.Ioc 0 T)) (hR : ContinuousOn yR (Set.Ico a 1))
    (hag : ∀ t ∈ Set.Icc a T, yL t = yR t) (ha : 0 < a) :
    ContinuousOn (fun t => if t ≤ T then yL t else yR t) (Set.Ioo 0 1) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy t T with h | h | h
  · have hc : ContinuousAt yL t := hL.continuousAt (Ioc_mem_nhds ht.1 h)
    refine hc.congr ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    simp [le_of_lt hs]
  · subst h
    rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, ?_⟩
    · have h1 : ContinuousWithinAt yL (Set.Iic t) t := by
        refine (hL t ⟨ht.1, le_rfl⟩).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨Set.Ioi 0, isOpen_Ioi, ht.1, fun s hs => ⟨hs.1, hs.2⟩⟩
      refine h1.congr (fun s hs => ?_) (by simp)
      simp [Set.mem_Iic.1 hs]
    · have h1 : ContinuousWithinAt yR (Set.Ici t) t := by
        refine (hR t ⟨haT, ht.2⟩).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨Set.Iio 1, isOpen_Iio, ht.2, fun s hs => ⟨le_trans haT hs.2, hs.1⟩⟩
      refine h1.congr (fun s hs => ?_) (by simp [hag t ⟨haT, le_rfl⟩])
      rcases eq_or_lt_of_le (Set.mem_Ici.1 hs) with h' | h'
      · rw [← h']; simp [hag t ⟨haT, le_rfl⟩]
      · simp [not_le.2 h']
  · have hc : ContinuousAt yR t := hR.continuousAt (Ico_mem_nhds (lt_of_le_of_lt haT h) ht.2)
    refine hc.congr ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    simp [not_le.2 hs]

/-- The limit point of a head lift is a root of the curve over the start point. -/
theorem head_limit_root {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) {yg : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hrt : ∀ t ∈ Set.Ioc (0 : ℝ) T, f.poly.eval x (l.point t) (yg t) = 0) {y' : ℂ}
    (hlim : Tendsto yg (𝓝[>] 0) (𝓝 y')) : f.poly.eval x (l.point 0) y' = 0 := by
  have hpt : Tendsto (fun t => l.point t) (𝓝[>] 0) (𝓝 (l.point 0)) := by
    have := l.continuous_point.tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  have hpair : Tendsto (fun t => (l.point t, yg t)) (𝓝[>] 0) (𝓝 (l.point 0, y')) := hpt.prodMk_nhds hlim
  have hc : Continuous (fun p : ℂ × ℂ => f.poly.eval x p.1 p.2) := f.poly.continuous_eval x
  have h1 := (hc.tendsto (l.point 0, y')).comp hpair
  have h2 : Tendsto (fun t => f.poly.eval x (l.point t) (yg t)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    exact (hrt t ⟨ht.1, ht.2.le⟩).symm
  exact tendsto_nhds_unique h1 h2

/-- The chart branch at the hand-off: the hand-off ball `y0 + τ*^k W` of a valid chart holds a root of the curve
over the point of the tail's start, and lies in the tube disc. -/
theorem handoff_root {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (xs : Fin n → FBall)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) (l : LegSpec n) (head : TubePiece)
    (zr tauS : FBall) (ch : EndChart n) {W : FBall}
    (htd : TailData S ch l.rev xs head.rev zr tauS)
    (hv : ch.valid S st f xs cert head.rev zr tauS = true)
    (hW : ch.wDisc? S st f xs head.rev tauS = some W) :
    ∃ y₀ : ℂ, (ch.handoffBall S xs tauS W).Contains S y₀ ∧
      f.poly.eval x ((l.at x).point head.t₀) y₀ = 0 := by
  obtain ⟨hZ, hY, hshape, hfin, he, τs, hτsc, hτs0, hτs⟩ := EndChart.tauStar?_sound hS hxs htd.2
  obtain ⟨W', hwd, -, -, -, hkraw, -, -⟩ := EndChart.valid_spec hv
  rw [hW] at hwd
  obtain rfl := Option.some.inj hwd
  have hPc : ch.curve f.poly = f.poly := by simp [EndChart.curve, hZ, hY]
  have hPe : ∀ z y : ℂ, (ch.curve f.poly).eval x z y = f.poly.eval x z y := fun z y => by rw [hPc]
  have hblow : ∀ τ w : ℂ, τ ≠ 0 → τ ^ ((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).2 *
      ((ch.curve f.poly).blowUp ch.a ch.kap ch.y0 ch.e ch.k).1.eval x τ w =
      f.poly.eval x (cpt x ch.a + cpt x ch.kap * τ ^ ch.e) (cpt x ch.y0 + τ ^ ch.k * w) := by
    intro τ w hτ
    have := CurvePoly.blowUp_eval_proved (ch.curve f.poly) ch.a ch.kap ch.y0 ch.e ch.k x τ w hτ
    rw [hPe] at this
    exact this
  have hτT : (tauDisc tauS).Contains S τs := by
    have := tauDisc_segment hS hτsc (r := 1) ⟨zero_le_one, le_rfl⟩
    simpa using this
  obtain ⟨w, ⟨hwW, hwq⟩, -⟩ := (krawczykDisc_sound hS hxs hτT hkraw).1
  refine ⟨cpt x ch.y0 + τs ^ ch.k * w, ?_, ?_⟩
  · exact FBall.add_sound (cexprEvalBall_sound hS hxs ch.y0)
      (FBall.mul_sound hS (FBall.pow_sound hS hτsc ch.k) hwW)
  · have h1 := hblow τs w hτs0
    rw [hwq, mul_zero] at h1
    have hpt : (l.at x).point head.t₀ = cpt x ch.a + cpt x ch.kap * τs ^ ch.e := by
      have hsh : l.shape ≠ LegShape.ray := hshape
      have e1 : ((l.rev).at x).point (((head.rev.t₁ : ℚ) : ℝ)) = (l.at x).point head.t₀ := by
        rw [LegSpec.rev_point hsh, head.rev_t1]; congr 1; ring
      rw [← e1]
      have := hτs
      rw [eq_sub_iff_add_eq] at this
      rw [← this]; ring
    rw [hpt]
    exact h1.symm

/-- A start chart with an exact ordinate and no inversion belongs to a finite place with an `.exact` selector, and
its datum is that place's. -/
theorem endChart_exact {n : ℕ} (c : IntrinsicSolvedCurveData n) (l : LegSpec n) (p : ℕ) {ch : EndChart n}
    (h : c.endChart l p 0 = some ch) (hex : ch.exactOrdinate = true) (hz : ch.invZ = false) :
    ∃ y0e e k, c.placeSelector p = some (PlaceSelector.exact y0e e k) ∧ ch.y0 = y0e ∧
      ∀ x : Fin n → ℝ, c.baseAt x p = some (cpt x ch.a) := by
  unfold IntrinsicSolvedCurveData.endChart at h
  cases hpl : c.marking.places[p]? with
  | none => rw [hpl] at h; simp at h
  | some pl =>
    rw [hpl] at h
    obtain ⟨base, sel⟩ := pl
    cases base with
    | infinity =>
      cases sel <;> simp at h
      subst h; simp at hz
    | finite a =>
      cases sel with
      | ordinal k a' b' =>
        simp only at h
        split at h <;> simp at h
        subst h; simp at hex
      | near cen =>
        simp only at h
        split at h <;> simp at h
        subst h; simp at hex
      | exact y0e e k =>
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨y0e, e, k, ?_, rfl, fun x => ?_⟩
        · simp [IntrinsicSolvedCurveData.placeSelector, hpl]
        · simp [IntrinsicSolvedCurveData.baseAt, hpl, BasePoint.atPoint]
      | atInfinity κ v0 e k => simp at h

end CatalanCore.Uniform.Decay.Machine
