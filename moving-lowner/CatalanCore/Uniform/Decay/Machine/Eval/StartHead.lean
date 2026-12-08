module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailF
public import CatalanCore.Uniform.Decay.Machine.Eval.TailWire
public import CatalanCore.Uniform.Decay.Machine.Eval.StartRev

@[expose] public section

/-!# DF05 start heads: a leg that starts at an integrable branch end (PERIOD-SPEC §10.1, OQ-1)

The first leg `l` starts at a marked end whose chart `ch` has `F''` of pole order `0` (`integrable`). Its tube
pieces start at `head.t₀ > 0`; on `(0, head.t₀]` the leg is the REVERSED tail of `l.rev` (T8, T9, T41 under
`t ↔ 1 - t`, `Eval/ChartStart`). Since the pole order is `0`, `∫_ε^{t₀} F'' dz` has an honest limit `L`, so `F'`
and `F` have honest limits at `0⁺` (`a0`, `b0`), and the lift is the primitive of `F''` anchored at `t₀`
(`liftHead`) with `value 0 = a0`, `phase 0 = b0`.

Contents: the glued root on `(0, T]` (`head_glue_root`, the reversal of `glued_root_from`); the lift `liftHead` and
its facts (admissible on `(0, 1)`, start limits, continuity on the closed leg); the window of the reflected lift
(`headWin`); the limit and enclosure of `∫_ε^{t₀} F'' dz` (`start_integral_limit`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology MeasureTheory

theorem TubePiece.rev_t0 (p : TubePiece) : (((p.rev).t₀ : ℚ) : ℝ) = 1 - (p.t₁ : ℝ) := by
  simp [TubePiece.rev]

theorem TubePiece.rev_t1 (p : TubePiece) : (((p.rev).t₁ : ℚ) : ℝ) = 1 - (p.t₀ : ℝ) := by
  simp [TubePiece.rev]

/-! ## The glued root on `(0, T]` -/

/-- The tube root on `[t₀, T]` of a leg that starts at an integrable branch end extends, by the chart branch of the
reversed tail, to one root of the curve on `(0, T]` with `lead ≠ 0`, `P_y ≠ 0`, `den F'' ≠ 0`, that has a limit
at `0⁺` (`y0` when the ordinate is exact). -/
theorem head_glue_root {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (head : TubePiece) (zr tauS : FBall) (ch : EndChart n) (T : ℝ)
    (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS)
    (hv : ch.valid S st f (b.toBalls S) cert head.rev zr tauS = true)
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ)) (hT : (head.t₁ : ℝ) ≤ T) (hT1 : T ≤ 1)
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true)
    {y : ℝ → ℂ} (hyc : ContinuousOn y (Set.Icc (head.t₀ : ℝ) T))
    (hsheet : ∀ t ∈ Set.Icc (head.t₀ : ℝ) T, ((l.at x).point t, y t) ∈ f.poly.sheets x)
    (hdisc0 : head.disc.Contains S (y head.t₀))
    (hdisc : ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (y t))
    (hden : ∀ t ∈ Set.Icc (head.t₀ : ℝ) T,
      f.secondDerivative.den.eval x ((l.at x).point t) (y t) ≠ 0) :
    ∃ yg : ℝ → ℂ, (∀ t ∈ Set.Icc (head.t₀ : ℝ) T, yg t = y t) ∧ ContinuousOn yg (Set.Ioc 0 T) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) T, f.poly.eval x ((l.at x).point t) (yg t) = 0) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) T, (f.poly.pder .y).eval x ((l.at x).point t) (yg t) ≠ 0) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) T, cpolyAt f.poly.lead x ((l.at x).point t) ≠ 0) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) T, f.secondDerivative.den.eval x ((l.at x).point t) (yg t) ≠ 0) ∧
      ∃ y' : ℂ, Tendsto yg (𝓝[>] 0) (𝓝 y') ∧ ((ch.exactOrdinate = true ∨ 1 ≤ ch.k) → y' = cpt x ch.y0) := by
  have hxs : ∀ j, ((b.toBalls S) j).Contains S (x j) := CertifiedParameters.toBalls_contains hS hx
  have hsh : l.shape ≠ LegShape.ray := (EndChart.tauStar?_sound hS hxs htd.2).2.2.1
  have e0 := head.rev_t0
  have e1 := head.rev_t1
  have h1 : (((head.rev.t₀ : ℚ) : ℝ)) < ((head.rev.t₁ : ℚ) : ℝ) := by rw [e0, e1]; linarith
  have h2 : (((head.rev.t₁ : ℚ) : ℝ)) < 1 := by rw [e1]; linarith
  have hrp : ∀ u : ℝ, ((l.rev).at x).point u = (l.at x).point (1 - u) := fun u => LegSpec.rev_point hsh x u
  have hmem : ∀ u ∈ Set.Icc (1 - T) (((head.rev.t₁ : ℚ) : ℝ)), 1 - u ∈ Set.Icc (head.t₀ : ℝ) T := by
    intro u hu; rw [e1] at hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨yg', hyg', hc', hr', hP', hl', hd'⟩ := glued_root_from f hS st b cert hx l.rev head.rev zr tauS ch (1 - T)
    htd hv (by rw [e1]; linarith) h1 h2 htube (y := fun u => y (1 - u))
    (hyc.comp (continuous_const.sub continuous_id).continuousOn hmem)
    (fun u hu => by rw [hrp]; exact hsheet _ (hmem u hu))
    (by show head.disc.Contains S (y (1 - ((head.rev.t₁ : ℚ) : ℝ))); rw [e1]; simpa using hdisc0)
    (fun u hu => by rw [hrp]; exact hden _ (hmem u hu))
  have hmem2 : ∀ t ∈ Set.Ioc (0 : ℝ) T, 1 - t ∈ Set.Ico (1 - T) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hpt : ∀ t : ℝ, ((l.rev).at x).point (1 - t) = (l.at x).point t := fun t => by
    rw [hrp, sub_sub_cancel]
  set yg : ℝ → ℂ := fun t => yg' (1 - t) with hyg
  have hcy : ContinuousOn yg (Set.Ioc 0 T) :=
    hc'.comp (continuous_const.sub continuous_id).continuousOn hmem2
  have hrt : ∀ t ∈ Set.Ioc (0 : ℝ) T, f.poly.eval x ((l.at x).point t) (yg t) = 0 := fun t ht => by
    have := hr' _ (hmem2 t ht); rwa [hpt] at this
  have hPt : ∀ t ∈ Set.Ioc (0 : ℝ) T, (f.poly.pder .y).eval x ((l.at x).point t) (yg t) ≠ 0 := fun t ht => by
    have := hP' _ (hmem2 t ht); rwa [hpt] at this
  have hlt : ∀ t ∈ Set.Ioc (0 : ℝ) T, cpolyAt f.poly.lead x ((l.at x).point t) ≠ 0 := fun t ht => by
    have := hl' _ (hmem2 t ht); rwa [hpt] at this
  have hdt : ∀ t ∈ Set.Ioc (0 : ℝ) T, f.secondDerivative.den.eval x ((l.at x).point t) (yg t) ≠ 0 :=
    fun t ht => by
      have := hd' _ (hmem2 t ht); rwa [hpt] at this
  have hag : ∀ t ∈ Set.Icc (head.t₀ : ℝ) T, yg t = y t := by
    intro t ht
    have := hyg' (1 - t) ⟨by linarith [ht.2], by rw [e1]; linarith [ht.1]⟩
    simpa [hyg] using this
  obtain ⟨y', hlim, hy'⟩ := start_limit f hS st b cert hx l head zr tauS ch htd hv hh01 hh0 htube
    ⟨yg, fun _ => 0, fun _ => 0⟩ (hcy.mono fun t ht => ⟨ht.1, (lt_of_lt_of_le ht.2 hT).le⟩)
    (fun t ht => ⟨hrt t ⟨ht.1, ht.2.le.trans hT⟩, hPt t ⟨ht.1, ht.2.le.trans hT⟩⟩)
    (fun t ht => by
      show head.disc.Contains S (yg t)
      rw [hag t ⟨ht.1.le, ht.2.le.trans hT⟩]
      exact hdisc t ht)
  refine ⟨yg, hag, hcy, hrt, hPt, hlt, hdt, y', ?_, hy'⟩
  exact hlim.snd_nhds

/-! ## The lift of a leg with a head -/

/-- `F'` of a head lift: the primitive of `F'' dz` anchored at `t₀` with value `v₀` there, and the start value
`a0` at `0`. -/
noncomputable def headV {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) (y : ℝ → ℂ) (t₀ : ℝ)
    (v₀ a0 : ℂ) : ℝ → ℂ :=
  fun t => if 0 < t then v₀ + ∫ u in t₀..t, legG f x l y u else a0

/-- The lift of a leg with a head: root `y`, `F'` anchored at `t₀` (`headV`), `F` the primitive from `0` of
`F' dz` with start constant `b0` (`F'` is continuous on `[0, 1)`). -/
noncomputable def liftHead {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) (y : ℝ → ℂ) (t₀ : ℝ)
    (v₀ a0 b0 : ℂ) : SheetLift :=
  ⟨y, headV f x l y t₀ v₀ a0, prim0 (fun t => headV f x l y t₀ v₀ a0 t * l.velocity) b0⟩

theorem primAt_hasDerivAt {g : ℝ → ℂ} {t₀ t : ℝ} (hg : ContinuousOn g (Set.Ioo 0 1))
    (h0 : t₀ ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (c : ℂ) :
    HasDerivAt (fun s => c + ∫ u in t₀..s, g u) (g t) t := by
  have hI : IntervalIntegrable g MeasureTheory.volume t₀ t :=
    ContinuousOn.intervalIntegrable (hg.mono (Set.ordConnected_Ioo.uIcc_subset h0 ht))
  have hm : StronglyMeasurableAtFilter g (𝓝 t) := hg.stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hc : ContinuousAt g t := hg.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  exact (intervalIntegral.integral_hasDerivAt_right hI hm hc).const_add c

section headlift
variable {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) (y : ℝ → ℂ) (t₀ : ℝ) (v₀ a0 : ℂ)

theorem headV_zero : headV f x l y t₀ v₀ a0 0 = a0 := by simp [headV]

theorem headV_pos {t : ℝ} (ht : 0 < t) :
    headV f x l y t₀ v₀ a0 t = v₀ + ∫ u in t₀..t, legG f x l y u := by simp [headV, ht]

variable {f x l y t₀ v₀ a0}

theorem headV_hasDerivAt (hG : ContinuousOn (legG f x l y) (Set.Ioo 0 1)) (h0 : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (headV f x l y t₀ v₀ a0) (legG f x l y t) t := by
  refine (primAt_hasDerivAt hG h0 ht v₀).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht.1] with s hs
  exact headV_pos f x l y t₀ v₀ a0 hs

theorem headV_tendsto_zero {L : ℂ}
    (hL : Tendsto (fun ε : ℝ => ∫ u in ε..t₀, legG f x l y u) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (headV f x l y t₀ v₀ a0) (𝓝[>] 0) (𝓝 (v₀ - L)) := by
  refine ((tendsto_const_nhds (x := v₀)).sub hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [headV_pos f x l y t₀ v₀ a0 hε, intervalIntegral.integral_symm ε t₀]; ring

theorem headV_continuousOn_Ico (hG : ContinuousOn (legG f x l y) (Set.Ioo 0 1))
    (h0 : t₀ ∈ Set.Ioo (0 : ℝ) 1) {L : ℂ} (hv : v₀ - L = a0)
    (hL : Tendsto (fun ε : ℝ => ∫ u in ε..t₀, legG f x l y u) (𝓝[>] 0) (𝓝 L)) :
    ContinuousOn (headV f x l y t₀ v₀ a0) (Set.Ico 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    have : ContinuousWithinAt (headV f x l y t₀ v₀ a0) (Set.Ioi 0) 0 := by
      show Tendsto _ _ _
      rw [headV_zero, ← hv]; exact headV_tendsto_zero hL
    exact (continuousWithinAt_Ioi_iff_Ici.1 this).mono Set.Ico_subset_Ici_self
  · exact (headV_hasDerivAt hG h0 ⟨h, ht.2⟩).continuousAt.continuousWithinAt

theorem headV_tendsto_zero' {L : ℂ} (hv : v₀ - L = a0)
    (hL : Tendsto (fun ε : ℝ => ∫ u in ε..t₀, legG f x l y u) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (headV f x l y t₀ v₀ a0) (𝓝[>] 0) (𝓝 a0) := by
  have := headV_tendsto_zero (v₀ := v₀) (a0 := a0) hL
  rwa [hv] at this

/-- Continuity of `F'` on the closed piece `[0, T]`, `T < 1`. -/
theorem headV_continuousOn_Icc (hG : ContinuousOn (legG f x l y) (Set.Ioo 0 1))
    (h0 : t₀ ∈ Set.Ioo (0 : ℝ) 1) {L : ℂ} (hv : v₀ - L = a0)
    (hL : Tendsto (fun ε : ℝ => ∫ u in ε..t₀, legG f x l y u) (𝓝[>] 0) (𝓝 L)) {T : ℝ} (hT : T < 1) :
    ContinuousOn (headV f x l y t₀ v₀ a0) (Set.Icc 0 T) :=
  (headV_continuousOn_Ico hG h0 hv hL).mono fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hT⟩

/-- Continuity of `F'` on the whole closed leg when the root and `den F''` are good up to the end. -/
theorem headV_continuousOn_one (hG : ContinuousOn (legG f x l y) (Set.Ioc 0 1))
    (h0 : t₀ ∈ Set.Ioo (0 : ℝ) 1) {L : ℂ} (hv : v₀ - L = a0)
    (hL : Tendsto (fun ε : ℝ => ∫ u in ε..t₀, legG f x l y u) (𝓝[>] 0) (𝓝 L)) :
    ContinuousOn (headV f x l y t₀ v₀ a0) (Set.Icc 0 1) ∧
    Tendsto (headV f x l y t₀ v₀ a0) (𝓝[<] 1) (𝓝 (headV f x l y t₀ v₀ a0 1)) := by
  have hG' : ContinuousOn (legG f x l y) (Set.Ioo 0 1) := hG.mono Set.Ioo_subset_Ioc_self
  have hI : IntervalIntegrable (legG f x l y) MeasureTheory.volume t₀ 1 :=
    ContinuousOn.intervalIntegrable (hG.mono (by
      rw [Set.uIcc_of_le h0.2.le]; exact fun u hu => ⟨lt_of_lt_of_le h0.1 hu.1, hu.2⟩))
  have hF := intervalIntegral.continuousOn_primitive_interval' hI (Set.left_mem_uIcc (a := t₀) (b := 1))
  rw [Set.uIcc_of_le h0.2.le] at hF
  have hlim1 : Tendsto (headV f x l y t₀ v₀ a0) (𝓝[<] 1) (𝓝 (headV f x l y t₀ v₀ a0 1)) := by
    have h1 : Tendsto (fun s => v₀ + ∫ u in t₀..s, legG f x l y u) (𝓝[<] 1)
        (𝓝 (v₀ + ∫ u in t₀..1, legG f x l y u)) :=
      (tendsto_const_nhds.add ((hF 1 ⟨h0.2.le, le_rfl⟩).tendsto.mono_left
        (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT h0.2))))
    rw [headV_pos f x l y t₀ v₀ a0 one_pos]
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    rw [headV_pos f x l y t₀ v₀ a0 hs.1]
  refine ⟨fun t ht => ?_, hlim1⟩
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst h
    have hcw : ContinuousWithinAt (headV f x l y t₀ v₀ a0) (Set.Iio 1) 1 := by
      show Tendsto _ _ _
      exact hlim1
    exact (continuousWithinAt_Iio_iff_Iic.1 hcw).mono Set.Icc_subset_Iic_self
  · exact (headV_continuousOn_Ico hG' h0 hv hL) t ⟨ht.1, h⟩ |>.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Set.Iio 1, isOpen_Iio, h, fun u hu => ⟨hu.2.1, hu.1⟩⟩)

end headlift

section headlift2
variable {n : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {l : Leg} {y : ℝ → ℂ} {t₀ : ℝ} {v₀ a0 : ℂ}

/-- The lift of a leg with a head is admissible on the interior. -/
theorem liftHead_admissible (hsh : l.shape ≠ LegShape.ray) (h0 : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hyc : ContinuousOn y (Set.Ioo 0 1))
    (hroot : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f.poly.eval x (l.point t) (y t) = 0)
    (hPy : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (f.poly.pder .y).eval x (l.point t) (y t) ≠ 0)
    (hlead : ∀ t ∈ Set.Ioo (0 : ℝ) 1, cpolyAt f.poly.lead x (l.point t) ≠ 0)
    (hden : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0)
    {L : ℂ} (hv : v₀ - L = a0)
    (hL : Tendsto (fun ε : ℝ => ∫ u in ε..t₀, legG f x l y u) (𝓝[>] 0) (𝓝 L)) (b0 : ℂ) :
    f.LiftAdmissible x l (liftHead f x l y t₀ v₀ a0 b0) := by
  have hG := legG_continuousOn f x l hyc hden
  have hV := headV_continuousOn_Ico hG h0 hv hL
  have hg2 : ContinuousOn (fun t => headV f x l y t₀ v₀ a0 t * l.velocity) (Set.Ico 0 1) :=
    hV.mul continuousOn_const
  rw [CurveForm.LiftAdmissible, Leg.interior_of_ne_ray hsh]
  refine ⟨hyc, fun t ht => ⟨hroot t ht, hPy t ht, hlead t ht, hden t ht⟩, fun t ht => ?_, fun t ht => ?_⟩
  · exact headV_hasDerivAt hG h0 ht
  · exact prim0_hasDerivAt hg2 b0 ht

theorem liftHead_value_zero (b0 : ℂ) : (liftHead f x l y t₀ v₀ a0 b0).value 0 = a0 := headV_zero f x l y t₀ v₀ a0

theorem liftHead_phase_zero (b0 : ℂ) : (liftHead f x l y t₀ v₀ a0 b0).phase 0 = b0 := prim0_zero _ _

theorem liftHead_startLim (h0 : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hyc : ContinuousOn y (Set.Ioo 0 1))
    (hden : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0)
    {L : ℂ} (hv : v₀ - L = a0)
    (hL : Tendsto (fun ε : ℝ => ∫ u in ε..t₀, legG f x l y u) (𝓝[>] 0) (𝓝 L)) (b0 : ℂ) {y' : ℂ}
    (hy : Tendsto y (𝓝[>] 0) (𝓝 y')) : (liftHead f x l y t₀ v₀ a0 b0).StartLim y' a0 b0 := by
  have hG := legG_continuousOn f x l hyc hden
  have hV := headV_continuousOn_Ico hG h0 hv hL
  exact ⟨hy, headV_tendsto_zero' hv hL, prim0_tendsto_zero (hV.mul continuousOn_const) b0⟩

/-- `F'` and `F` of a head lift are continuous on `[0, T]` for `T < 1`. -/
theorem liftHead_cont_Icc (h0 : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hyc : ContinuousOn y (Set.Ioo 0 1))
    (hden : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0)
    {L : ℂ} (hv : v₀ - L = a0)
    (hL : Tendsto (fun ε : ℝ => ∫ u in ε..t₀, legG f x l y u) (𝓝[>] 0) (𝓝 L)) (b0 : ℂ) {T : ℝ} (hT : T < 1) :
    ContinuousOn (liftHead f x l y t₀ v₀ a0 b0).value (Set.Icc 0 T) ∧
      ContinuousOn (liftHead f x l y t₀ v₀ a0 b0).phase (Set.Icc 0 T) := by
  have hG := legG_continuousOn f x l hyc hden
  have hV := headV_continuousOn_Ico hG h0 hv hL
  exact ⟨hV.mono fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hT⟩,
    (prim0_continuousOn_Ico (hV.mul continuousOn_const) b0).mono fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hT⟩⟩

/-- `F'` and `F` of a head lift are continuous on `[0, 1)`. -/
theorem liftHead_cont_Ico (h0 : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hyc : ContinuousOn y (Set.Ioo 0 1))
    (hden : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0)
    {L : ℂ} (hv : v₀ - L = a0)
    (hL : Tendsto (fun ε : ℝ => ∫ u in ε..t₀, legG f x l y u) (𝓝[>] 0) (𝓝 L)) (b0 : ℂ) :
    ContinuousOn (liftHead f x l y t₀ v₀ a0 b0).value (Set.Ico 0 1) ∧
      ContinuousOn (liftHead f x l y t₀ v₀ a0 b0).phase (Set.Ico 0 1) := by
  have hG := legG_continuousOn f x l hyc hden
  have hV := headV_continuousOn_Ico hG h0 hv hL
  exact ⟨hV, prim0_continuousOn_Ico (hV.mul continuousOn_const) b0⟩

/-- A head lift whose root and `den F''` are good up to the closed end: continuity on `[0, 1]` and the end limits. -/
theorem liftHead_end (h0 : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hyc : ContinuousOn y (Set.Ioc 0 1))
    (hden : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0)
    {L : ℂ} (hv : v₀ - L = a0)
    (hL : Tendsto (fun ε : ℝ => ∫ u in ε..t₀, legG f x l y u) (𝓝[>] 0) (𝓝 L)) (b0 : ℂ) :
    ContinuousOn (liftHead f x l y t₀ v₀ a0 b0).value (Set.Icc 0 1) ∧
      ContinuousOn (liftHead f x l y t₀ v₀ a0 b0).phase (Set.Icc 0 1) ∧
      Tendsto y (𝓝[<] 1) (𝓝 (y 1)) ∧
      Tendsto (liftHead f x l y t₀ v₀ a0 b0).value (𝓝[<] 1) (𝓝 ((liftHead f x l y t₀ v₀ a0 b0).value 1)) ∧
      Tendsto (liftHead f x l y t₀ v₀ a0 b0).phase (𝓝[<] 1) (𝓝 ((liftHead f x l y t₀ v₀ a0 b0).phase 1)) := by
  have hG := legG_continuousOn f x l hyc hden
  obtain ⟨hV, hV1⟩ := headV_continuousOn_one hG h0 hv hL
  have hg2 := hV.mul (continuousOn_const (c := l.velocity))
  have hI2 : Set.Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Icc_self
  have hy1 : Tendsto y (𝓝[<] 1) (𝓝 (y 1)) :=
    ((hyc 1 ⟨zero_lt_one, le_rfl⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Set.Ioi 0, isOpen_Ioi,
      zero_lt_one, fun u hu => hu⟩)).tendsto.mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self |>.trans
        (by
          intro s hs
          exact hs))
  exact ⟨hV, prim0_continuousOn_Icc zero_le_one hg2 b0, hy1, hV1, prim0_tendsto_one hg2 b0⟩

end headlift2

/-! ## Windows of the lift -/

/-- The window facts of a lift that is admissible on the leg, at a chord end. -/
theorem TailWin.of_lift {n S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {l : LegSpec n} {tail : TubePiece}
    {s : SheetLift} (hsh : l.shape ≠ LegShape.ray) (hadm : f.LiftAdmissible x (l.at x) s)
    (h00 : (0 : ℝ) ≤ tail.t₀) (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t))
    (hvc : ContinuousOn s.value (Set.Ico (tail.t₁ : ℝ) 1))
    (hphc : ContinuousOn s.phase (Set.Ico (tail.t₁ : ℝ) 1)) : TailWin S f x l tail s := by
  have hint : (l.at x).interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray (l := l.at x) hsh
  obtain ⟨hy, hsheet, hd1, hd2⟩ := hadm
  rw [hint] at hy hsheet hd1 hd2
  have hsub : Set.Ioo (tail.t₀ : ℝ) 1 ⊆ Set.Ioo 0 1 := fun t ht => ⟨lt_of_le_of_lt h00 ht.1, ht.2⟩
  have hsub' : Set.Ioo (tail.t₁ : ℝ) 1 ⊆ Set.Ioo 0 1 := fun t ht =>
    ⟨lt_of_le_of_lt h00 (lt_trans ht01 ht.1), ht.2⟩
  exact ⟨h00, ht01, ht1, hy.mono hsub, fun t ht => (hsheet t (hsub ht)).1,
    fun t ht => (hsheet t (hsub ht)).2.1, hdisc, hvc, hphc, fun t ht => hd1 t (hsub' ht),
    fun t ht => hd2 t (hsub' ht)⟩

/-- The window of the REFLECTED lift at the head: `s.refl` satisfies the end-theorem hypotheses for
`(l.rev, head.rev)`. -/
theorem headWin {n S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {l : LegSpec n} {head : TubePiece}
    (hsh : l.shape ≠ LegShape.ray) (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ))
    (hh1 : (head.t₁ : ℝ) ≤ 1) {s : SheetLift} (hadm : f.LiftAdmissible x (l.at x) s)
    (hdisc : ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (s.y t))
    (hvc : ContinuousOn s.value (Set.Ioc 0 (head.t₀ : ℝ)))
    (hphc : ContinuousOn s.phase (Set.Ioc 0 (head.t₀ : ℝ))) :
    TailWin S f x l.rev head.rev s.refl := by
  obtain ⟨hadm', hd', h1, h2, h3⟩ := start_reflect_data (S := S) f hsh hh01 hh0 s hadm hh1 hdisc
  have hmem : ∀ u ∈ Set.Ico (((head.rev.t₁ : ℚ) : ℝ)) 1, 1 - u ∈ Set.Ioc 0 (head.t₀ : ℝ) := by
    intro u hu; rw [head.rev_t1] at hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact TailWin.of_lift hsh hadm' h3 h1 h2 hd'
    (hvc.comp (continuous_const.sub continuous_id).continuousOn hmem)
    (hphc.comp (continuous_const.sub continuous_id).continuousOn hmem)

/-! ## The start integral of `F''` has a limit when the pole order is `0` -/

theorem start_Gint_eq {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : LegSpec n) (hsh : l.shape ≠ LegShape.ray)
    (head : TubePiece) (y : ℝ → ℂ) (ε : ℝ) :
    ∫ t in ε..(head.t₀ : ℝ), f.secondDerivative.value x ((l.at x).point t) (y t) * (l.at x).velocity =
      -(∫ t in (((head.rev.t₁ : ℚ) : ℝ))..(1 - ε),
        f.secondDerivative.value x (((l.rev).at x).point t) (y (1 - t)) * ((l.rev).at x).velocity) := by
  have hk : (fun t : ℝ => f.secondDerivative.value x (((l.rev).at x).point t) (y (1 - t)) *
      ((l.rev).at x).velocity) = fun t => (fun u : ℝ => -(f.secondDerivative.value x ((l.at x).point u) (y u) *
        (l.at x).velocity)) (1 - t) := by
    funext t
    rw [LegSpec.rev_point hsh, LegSpec.rev_velocity hsh]; ring
  rw [hk, intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => -(f.secondDerivative.value x ((l.at x).point u) (y u) * (l.at x).velocity)) 1,
    intervalIntegral.integral_neg]
  have e1 : (1 : ℝ) - (1 - ε) = ε := by ring
  have e2 : (1 : ℝ) - ((head.rev.t₁ : ℚ) : ℝ) = head.t₀ := by rw [head.rev_t1]; ring
  rw [e1, e2]; ring

/-- The start tail `∫_ε^{t₀} F'' dz` of an integrable head (pole order `0`) converges, and the start enclosure
contains its limit. -/
theorem start_integral_limit {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (head : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS) {I F' F : FBall}
    (hI : startTailEnclosure? S st f (b.toBalls S) head zr tauS ch .phaseDerivative cert = some (I, F', F))
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ))
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true)
    (hq : ch.poleOrder f.secondDerivative = 0)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioo 0 (head.t₁ : ℝ)))
    (hs : ∀ t ∈ Set.Ioo (0 : ℝ) head.t₁, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (s.y t)) :
    ∃ L : ℂ, Tendsto (fun ε : ℝ => ∫ t in ε..(head.t₀ : ℝ),
        f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) (𝓝[>] 0) (𝓝 L) ∧
      I.Contains S L := by
  have hxs : ∀ j, ((b.toBalls S) j).Contains S (x j) := CertifiedParameters.toBalls_contains hS hx
  have hsh : l.shape ≠ LegShape.ray := (EndChart.tauStar?_sound hS hxs htd.2).2.2.1
  obtain ⟨hc', hs', hd'⟩ := startHyps f (S := S) (x := x) hsh hh01 s hsc hs hdisc
  have h1 : (((head.rev.t₀ : ℚ) : ℝ)) < ((head.rev.t₁ : ℚ) : ℝ) := by
    rw [head.rev_t0, head.rev_t1]; linarith
  have h2 : (((head.rev.t₁ : ℚ) : ℝ)) < 1 := by rw [head.rev_t1]; linarith
  unfold startTailEnclosure? at hI
  obtain ⟨r0, hr0, hr0e⟩ := Option.map_eq_some_iff.mp hI
  obtain ⟨I0, F0', F0⟩ := r0
  simp only [Prod.mk.injEq] at hr0e
  obtain ⟨P, r, L, he, hfp, hL, hdeg, hr⟩ := finitePart_chart_deg f hS st b cert hx l.rev head.rev zr tauS ch htd hr0
    h1 h2 htube ⟨fun u => s.y (1 - u), fun _ => 0, fun _ => 0⟩ hc' hs' hd'
  have hP : P = 0 := poly_eq_zero_of_coeff fun m hm => hdeg m (by omega)
  have hlim := hasFinitePartE_zero_tendsto hfp hP (hr hq)
  refine ⟨-L, ?_, ?_⟩
  · refine hlim.neg.congr (fun ε => ?_)
    rw [start_Gint_eq f x l hsh head s.y ε]
  · rw [← hr0e.1]
    exact FBall.neg_sound hL

#print axioms head_glue_root
#print axioms liftHead_admissible
#print axioms liftHead_end
#print axioms headWin
#print axioms start_integral_limit

end CatalanCore.Uniform.Decay.Machine
