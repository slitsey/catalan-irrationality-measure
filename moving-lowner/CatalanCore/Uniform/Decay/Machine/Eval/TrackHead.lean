module

public import CatalanCore.Uniform.Decay.Machine.Eval.StartHead
public import CatalanCore.Uniform.Decay.Machine.Eval.TailWireLog
public import CatalanCore.Uniform.Decay.Machine.Eval.RowSound
public import CatalanCore.Uniform.Decay.Machine.Eval.TailWireRay

@[expose] public section

/-!# DF05 start heads: the tracked leg with a head, and the head's contribution to the integral fold

`LegTrack` (moved here from `Assemble`) gains the field `head`, the mirror of `tail`: the end chart of the start
place, the first tube piece (which starts at `t₀ > 0`), the `z`-range and `τ*` of the REVERSED tail, and the
principal certificate. The head's contribution to a fold is the NEGATIVE of the reversed tail ball (`headBall?`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology MeasureTheory

/-- One tracked leg: its spec, the tube pieces, the end chart with its tail piece and tail ball when the end is a
marked singular end, and the start chart with its head piece when the START is an integrable branch end. -/
structure LegTrack (n : ℕ) where
  spec : LegSpec n
  pieces : List TubePiece
  tail : Option (EndChart n × TubePiece × FBall × FBall × PrincipalCert n)
  head : Option (EndChart n × TubePiece × FBall × FBall × PrincipalCert n)

/-- The parameter where the tube part of a tracked leg ends: `1`, or the end `t₁` of the chart tail. -/
def LegTrack.endT {n : ℕ} (lt : LegTrack n) : ℚ :=
  match lt.tail with
  | none => 1
  | some (_, tail, _, _, _) => tail.t₁

theorem LegTrack.endT_none {n : ℕ} {lt : LegTrack n} (h : lt.tail = none) : lt.endT = 1 := by
  simp [LegTrack.endT, h]

theorem LegTrack.endT_some {n : ℕ} {lt : LegTrack n} {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (h : lt.tail = some (ch, tail, zr, tauS, cert)) : lt.endT = tail.t₁ := by
  simp [LegTrack.endT, h]

theorem LegTrack.head_cases {n : ℕ} (lt : LegTrack n) :
    lt.head = none ∨ ∃ ch hd zr tauS cert, lt.head = some (ch, hd, zr, tauS, cert) := by
  rcases h : lt.head with _ | ⟨ch, hd, zr, tauS, cert⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨ch, hd, zr, tauS, cert, rfl⟩

/-- The parameter where the tube part of a tracked leg starts: `0`, or the start `t₀ > 0` of the head piece. -/
def LegTrack.startT {n : ℕ} (lt : LegTrack n) : ℚ :=
  match lt.head with
  | none => 0
  | some (_, hd, _, _, _) => hd.t₀

theorem LegTrack.startT_none {n : ℕ} {lt : LegTrack n} (h : lt.head = none) : lt.startT = 0 := by
  simp [LegTrack.startT, h]

theorem LegTrack.startT_some {n : ℕ} {lt : LegTrack n} {ch : EndChart n} {hd : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (h : lt.head = some (ch, hd, zr, tauS, cert)) : lt.startT = hd.t₀ := by
  simp [LegTrack.startT, h]

/-- Only the last leg of a route carries a chart tail. -/
def TailsLast {n : ℕ} : List (LegTrack n) → Prop
  | [] => True
  | [_] => True
  | lt :: q :: r => lt.tail = none ∧ TailsLast (q :: r)

/-! ## A ball containing a given point -/

theorem exists_fball_contains {S : ℕ} (hS : 0 < S) (z : ℂ) : ∃ b : FBall, b.Contains S z := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  refine ⟨⟨⌊(S : ℝ) * z.re⌋, ⌊(S : ℝ) * z.im⌋, 2⟩, ?_⟩
  have hz : z = (⟨(S : ℝ) * z.re / S, (S : ℝ) * z.im / S⟩ : ℂ) := by
    apply Complex.ext <;> simp <;> field_simp
  have h1 : |(S : ℝ) * z.re - ((⌊(S : ℝ) * z.re⌋ : ℤ) : ℝ)| ≤ 1 := by
    rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have h2 : |(S : ℝ) * z.im - ((⌊(S : ℝ) * z.im⌋ : ℤ) : ℝ)| ≤ 1 := by
    rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have := norm_round_le hS ((S : ℝ) * z.re) ((S : ℝ) * z.im) ⌊(S : ℝ) * z.re⌋ ⌊(S : ℝ) * z.im⌋ h1 h2
  rw [← hz] at this
  unfold FBall.Contains
  simpa [FBall.cen] using this

/-! ## The finite part of a continuous integrand is its integral -/

theorem intFP_tendsto {g : ℝ → ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀) (hg : ContinuousOn g (Set.Icc 0 t₀)) :
    Tendsto (fun ε : ℝ => ∫ u in ε..t₀, g u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..t₀, g u)) := by
  have hI : IntervalIntegrable g MeasureTheory.volume 0 t₀ := hg.intervalIntegrable_of_Icc ht₀.le
  have hc := intervalIntegral.continuousOn_primitive_interval' hI (Set.left_mem_uIcc (a := (0 : ℝ)) (b := t₀))
  rw [Set.uIcc_of_le ht₀.le] at hc
  have h2 : Set.Icc (0 : ℝ) t₀ ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT ht₀) Set.Ioo_subset_Icc_self
  have hlim : Tendsto (fun ε : ℝ => ∫ u in (0 : ℝ)..ε, g u) (𝓝[>] 0) (𝓝 0) := by
    have := (hc 0 ⟨le_rfl, ht₀.le⟩).tendsto.mono_left (nhdsWithin_le_iff.2 h2)
    simpa using this
  have := (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..t₀, g u)).sub hlim
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht₀] with ε hε
  have hIε : IntervalIntegrable g MeasureTheory.volume 0 ε :=
    (hg.mono (Set.Icc_subset_Icc_right hε.2.le)).intervalIntegrable_of_Icc hε.1.le
  exact intervalIntegral.integral_interval_sub_left hI hIε

theorem hasFinitePartE_eq_integral {e : ℕ} (he : 0 < e) {g : ℝ → ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hg : ContinuousOn g (Set.Icc 0 t₀)) {P : Polynomial ℂ} {r L : ℂ}
    (h : HasFinitePartE e (fun ε : ℝ => ∫ u in ε..t₀, g u) P r L) : L = ∫ u in (0 : ℝ)..t₀, g u := by
  have h0 : HasFinitePartE 1 (fun ε : ℝ => ∫ u in ε..t₀, g u) 0 0 (∫ u in (0 : ℝ)..t₀, g u) :=
    ⟨by simp, by simpa using intFP_tendsto ht₀ hg⟩
  exact (hasFinitePartE_unique he one_pos h h0).2

/-! ## The head ball -/

/-- The start-tail ball: the NEGATIVE of the reversed tail ball (`g1 ∋ F'(t₀)`, `g0 ∋ F(t₀)`). -/
def headBall? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall) (l : LegSpec n)
    (ch : EndChart n) (hd : TubePiece) (zr tauS : FBall) (cert : PrincipalCert n)
    (d : ClosedFormDifferential) (g1 g0 : FBall) : Option FBall :=
  (tailBall? S st f xs l.rev ch hd.rev zr tauS cert d g1 g0).map FBall.neg

/-- The end values and the head ball of a tracked leg: with a head, `F'(t₀) = F'(0) + L1` and
`F(t₀) = F(0) + ∫_0^{t₀} F' dz`, the head ball is the finite part of `∫_ε^{t₀} density d`; without a head, the
inputs and the zero ball. -/
def headConsts? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall) (lt : LegTrack n)
    (d : ClosedFormDifferential) (f1 f0 : FBall) : Option (FBall × FBall × FBall) :=
  match lt.head with
  | none => some (f1, f0, FBall.zero)
  | some (ch, hd, zr, tauS, cert) =>
    (startTailEnclosure? S st f xs hd zr tauS ch .phaseDerivative cert).bind fun r =>
      let g1 := FBall.add f1 r.1
      (headBall? S st f xs lt.spec ch hd zr tauS cert .phaseDerivative g1 FBall.zero).bind fun B2 =>
        let g0 := FBall.add f0 B2
        (headBall? S st f xs lt.spec ch hd zr tauS cert d g1 g0).map fun B => (g1, g0, B)

theorem headConsts?_none {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall) {lt : LegTrack n}
    (h : lt.head = none) (d : ClosedFormDifferential) (f1 f0 : FBall) :
    headConsts? S st f xs lt d f1 f0 = some (f1, f0, FBall.zero) := by
  simp [headConsts?, h]

/-- The `F'`-tail ball does not read the carried `F`. -/
theorem tailBall?_phaseDerivative_f0 {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall)
    (l : LegSpec n) (ch : EndChart n) (tail : TubePiece) (zr tauS : FBall) (cert : PrincipalCert n)
    (f1 f0 f0' : FBall) :
    tailBall? S st f xs l ch tail zr tauS cert .phaseDerivative f1 f0 =
      tailBall? S st f xs l ch tail zr tauS cert .phaseDerivative f1 f0' := by
  simp [tailBall?, tailBallLin?, tailBallOfJet?]

/-- Soundness of the head ball for an abstract lift whose reflection satisfies the window. -/
theorem headBall?_sound {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (hd : TubePiece)
    (zr tauS : FBall) (ch : EndChart n) (htd : TailData S ch l.rev (b.toBalls S) hd.rev zr tauS)
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) hd.rev.t₀ hd.rev.t₁) hd.rev.disc = true)
    {s : SheetLift} (hw : TailWin S f x l.rev hd.rev s.refl) (d : ClosedFormDifferential)
    {g1 g0 B : FBall} (hB : headBall? S st f (b.toBalls S) l ch hd zr tauS cert d g1 g0 = some B)
    (hf1 : g1.Contains S (s.value hd.t₀)) (hf0 : g0.Contains S (s.phase hd.t₀)) :
    (∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
        (fun ε : ℝ => ∫ t in ε..(hd.t₀ : ℝ), f.density x d (l.at x) s t) P r L ∧ B.Contains S L) ∧
    (d = ClosedFormDifferential.logarithmicPhaseDerivative → ∃ m : ℝ, 0 < m ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) hd.t₀, m ≤ ‖s.phase t‖) := by
  have hxs : ∀ j, ((b.toBalls S) j).Contains S (x j) := CertifiedParameters.toBalls_contains hS hx
  have hsh : l.shape ≠ LegShape.ray := (EndChart.tauStar?_sound hS hxs htd.2).2.2.1
  unfold headBall? at hB
  obtain ⟨B0, hB0, rfl⟩ := Option.map_eq_some_iff.1 hB
  have hr1 : (((hd.rev.t₁ : ℚ) : ℝ)) = 1 - (hd.t₀ : ℝ) := hd.rev_t1
  have hf1' : g1.Contains S (s.refl.value ((hd.rev.t₁ : ℚ) : ℝ)) := by
    rw [SheetLift.refl_value, hr1, sub_sub_cancel]; exact hf1
  have hf0' : g0.Contains S (s.refl.phase ((hd.rev.t₁ : ℚ) : ℝ)) := by
    rw [SheetLift.refl_phase, hr1, sub_sub_cancel]; exact hf0
  obtain ⟨⟨P, r, L, hFP, hBL⟩, hm⟩ := tailBall?_sound_win hS f st b cert hx l.rev hd.rev zr tauS ch htd htube hw d
    hB0 hf1' hf0'
  refine ⟨⟨-P, -r, -L, ?_, FBall.neg_sound hBL⟩, fun hlog => ?_⟩
  · have hFP' : HasFinitePartE ch.e (fun ε : ℝ => ∫ u in (1 - (hd.t₀ : ℝ))..(1 - ε),
        f.density x d ((l.rev).at x) s.refl u) P r L := by
      simpa only [hr1] using hFP
    exact CurveForm.hasFinitePartE_start_of_rev f x d l hsh s (hd.t₀ : ℝ) hFP'
  · obtain ⟨m, hm0, hmb⟩ := hm hlog
    refine ⟨m, hm0, fun t ht => ?_⟩
    have := hmb (1 - t) ⟨by rw [hr1]; linarith [ht.2], by linarith [ht.1]⟩
    simpa [SheetLift.refl_phase] using this

set_option maxHeartbeats 400000 in
/-- What the head constants and the head ball of a tracked leg enclose, for a lift `s` of the leg that is continuous
on `[0, t₀]` (`s.value 0`, `s.phase 0` are the start limits) and whose tube disc over the head piece is `hd.disc`. -/
theorem headConsts?_sound {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    {x : Fin n → ℝ} (hx : b.Mem x) (lt : LegTrack n) {ch : EndChart n} {hd : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (hh : lt.head = some (ch, hd, zr, tauS, cert))
    (htd : TailData S ch lt.spec.rev (b.toBalls S) hd.rev zr tauS)
    (hh01 : (hd.t₀ : ℝ) < hd.t₁) (hh0 : 0 < (hd.t₀ : ℝ)) (hh1 : (hd.t₁ : ℝ) ≤ 1)
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (lt.spec.rev.pieceBall S (b.toBalls S) hd.rev.t₀ hd.rev.t₁) hd.rev.disc = true)
    (hq : ch.poleOrder f.secondDerivative = 0)
    {s : SheetLift} (hadm : f.LiftAdmissible x (lt.spec.at x) s)
    (hdisc : ∀ t ∈ Set.Ioo (hd.t₀ : ℝ) hd.t₁, hd.disc.Contains S (s.y t))
    (hcv : ContinuousOn s.value (Set.Icc 0 (hd.t₀ : ℝ))) (hcp : ContinuousOn s.phase (Set.Icc 0 (hd.t₀ : ℝ)))
    (d : ClosedFormDifferential) {f1 f0 g1 g0 Bh : FBall}
    (hf1 : f1.Contains S (s.value 0)) (hf0 : f0.Contains S (s.phase 0))
    (h : headConsts? S st f (b.toBalls S) lt d f1 f0 = some (g1, g0, Bh)) :
    g1.Contains S (s.value hd.t₀) ∧ g0.Contains S (s.phase hd.t₀) ∧
    Bh.Contains S (∫ t in (0 : ℝ)..(hd.t₀ : ℝ), legIntegrand (lt.spec.at x) d s.value s.phase t) ∧
    (d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ t ∈ Set.Icc (0 : ℝ) hd.t₀, s.phase t ≠ 0) := by
  have hxs : ∀ j, ((b.toBalls S) j).Contains S (x j) := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨-, -, hsh, -, he1, -⟩ := EndChart.tauStar?_sound hS hxs htd.2
  have he : 0 < ch.e := he1
  unfold headConsts? at h
  rw [hh] at h
  dsimp only at h
  obtain ⟨⟨I1, F1', F1⟩, hr, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  obtain ⟨B2, hB2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨B, hB, hres⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl, rfl⟩ := hres
  have hint : (lt.spec.at x).interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray (l := lt.spec.at x) hsh
  have hadm0 := hadm
  obtain ⟨hyc, hsheet, hd1, hd2⟩ := hadm
  rw [hint] at hyc hsheet hd1 hd2
  have ht1 : (hd.t₀ : ℝ) < 1 := lt_of_lt_of_le hh01 hh1
  have hGc := curveFun_legG_continuousOn f.secondDerivative x (lt.spec.at x) hyc
    (fun t ht => (hsheet t ht).2.2.2)
  have hsc : ContinuousOn s.y (Set.Ioo 0 (hd.t₁ : ℝ)) :=
    hyc.mono fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hh1⟩
  have hs : ∀ t ∈ Set.Ioo (0 : ℝ) hd.t₁, f.poly.eval x ((lt.spec.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((lt.spec.at x).point t) (s.y t) ≠ 0 := fun t ht =>
    ⟨(hsheet t ⟨ht.1, lt_of_lt_of_le ht.2 hh1⟩).1, (hsheet t ⟨ht.1, lt_of_lt_of_le ht.2 hh1⟩).2.1⟩
  obtain ⟨L1, hlim1, hI1⟩ := start_integral_limit f hS st b cert hx lt.spec hd zr tauS ch htd hr hh01 hh0 htube hq
    s hsc hs hdisc
  have hmemI : Set.Icc (0 : ℝ) hd.t₀ ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT hh0) Set.Ioo_subset_Icc_self
  have hvt : Tendsto (fun ε : ℝ => ∫ u in ε..(hd.t₀ : ℝ), f.secondDerivative.value x ((lt.spec.at x).point u) (s.y u) *
      (lt.spec.at x).velocity) (𝓝[>] 0) (𝓝 (s.value hd.t₀ - s.value 0)) := by
    have h1 : Tendsto (fun ε : ℝ => s.value hd.t₀ - s.value ε) (𝓝[>] 0) (𝓝 (s.value hd.t₀ - s.value 0)) :=
      tendsto_const_nhds.sub ((hcv 0 ⟨le_rfl, hh0.le⟩).tendsto.mono_left (nhdsWithin_le_iff.2 hmemI))
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hh0] with ε hε
    have hab : ε ≤ (hd.t₀ : ℝ) := hε.2.le
    have hsub : Set.Icc ε (hd.t₀ : ℝ) ⊆ Set.Ioo 0 1 := fun t ht => ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 ht1⟩
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hcv.mono (Set.Icc_subset_Icc_left hε.1.le))
      (fun t ht => hd1 t ⟨lt_trans hε.1 ht.1, lt_trans ht.2 ht1⟩)
      ((hGc.mono hsub).intervalIntegrable_of_Icc hab)
    exact this.symm
  have hL1 : L1 = s.value hd.t₀ - s.value 0 := tendsto_nhds_unique hlim1 hvt
  have hg1 : (FBall.add f1 I1).Contains S (s.value hd.t₀) := by
    have := FBall.add_sound hf1 hI1
    rwa [show s.value 0 + L1 = s.value hd.t₀ by rw [hL1]; ring] at this
  have hvv : ContinuousOn (fun t => s.value t * (lt.spec.at x).velocity) (Set.Icc 0 (hd.t₀ : ℝ)) :=
    hcv.mul continuousOn_const
  have hph : ∫ t in (0 : ℝ)..(hd.t₀ : ℝ), s.value t * (lt.spec.at x).velocity = s.phase hd.t₀ - s.phase 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh0.le hcp
      (fun t ht => hd2 t ⟨ht.1, lt_trans ht.2 ht1⟩) (hvv.intervalIntegrable_of_Icc hh0.le)
  have hw : TailWin S f x lt.spec.rev hd.rev s.refl :=
    headWin (S := S) (f := f) (x := x) (l := lt.spec) (head := hd) hsh hh01 hh0 hh1 (s := s) hadm0 hdisc
      (hcv.mono Set.Ioc_subset_Icc_self) (hcp.mono Set.Ioc_subset_Icc_self)
  obtain ⟨f0', hf0'⟩ := exists_fball_contains hS (s.phase hd.t₀)
  have hB2' : headBall? S st f (b.toBalls S) lt.spec ch hd zr tauS cert .phaseDerivative (FBall.add f1 I1) f0' =
      some B2 := by
    unfold headBall? at hB2 ⊢
    rwa [tailBall?_phaseDerivative_f0 S st f (b.toBalls S) lt.spec.rev ch hd.rev zr tauS cert (FBall.add f1 I1)
      FBall.zero f0'] at hB2
  obtain ⟨⟨P2, r2, L2, hfp2, hBL2⟩, -⟩ := headBall?_sound hS f st b cert hx lt.spec hd zr tauS ch htd htube hw
    .phaseDerivative hB2' hg1 hf0'
  have hdens2 : (fun ε : ℝ => ∫ t in ε..(hd.t₀ : ℝ), f.density x .phaseDerivative (lt.spec.at x) s t) =
      fun ε => ∫ t in ε..(hd.t₀ : ℝ), s.value t * (lt.spec.at x).velocity := by
    funext ε; rfl
  rw [hdens2] at hfp2
  have hL2 := hasFinitePartE_eq_integral he hh0 hvv hfp2
  have hg0 : (FBall.add f0 B2).Contains S (s.phase hd.t₀) := by
    have := FBall.add_sound hf0 hBL2
    rwa [hL2, hph, show s.phase 0 + (s.phase hd.t₀ - s.phase 0) = s.phase hd.t₀ by ring] at this
  obtain ⟨⟨P, r, L, hfp, hBL⟩, hm⟩ := headBall?_sound hS f st b cert hx lt.spec hd zr tauS ch htd htube hw d hB hg1 hg0
  have hne : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ t ∈ Set.Icc (0 : ℝ) hd.t₀, s.phase t ≠ 0 := by
    intro hlog t ht
    obtain ⟨m, hm0, hmb⟩ := hm hlog
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have hlim := (hcp 0 ⟨le_rfl, hh0.le⟩).tendsto.mono_left (nhdsWithin_le_iff.2 hmemI)
      have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), m ≤ ‖s.phase u‖ := by
        filter_upwards [Ioo_mem_nhdsGT hh0] with u hu using hmb u ⟨hu.1, hu.2.le⟩
      have := ge_of_tendsto hlim.norm hev
      intro hz
      rw [hz, norm_zero] at this
      linarith
    · intro hz
      have := hmb t ⟨h0, ht.2⟩
      rw [hz, norm_zero] at this
      linarith
  have hdc : ContinuousOn (legIntegrand (lt.spec.at x) d s.value s.phase) (Set.Icc 0 (hd.t₀ : ℝ)) :=
    legIntegrand_continuousOn (lt.spec.at x) d hcv hcp hne
  have hdens : (fun ε : ℝ => ∫ t in ε..(hd.t₀ : ℝ), f.density x d (lt.spec.at x) s t) =
      fun ε => ∫ t in ε..(hd.t₀ : ℝ), legIntegrand (lt.spec.at x) d s.value s.phase t := by
    funext ε
    congr 1
    funext t
    exact CurveForm.density_eq_legIntegrand f x d (lt.spec.at x) s t
  rw [hdens] at hfp
  have hL := hasFinitePartE_eq_integral he hh0 hdc hfp
  exact ⟨hg1, hg0, by rw [← hL]; exact hBL, hne⟩

end CatalanCore.Uniform.Decay.Machine
