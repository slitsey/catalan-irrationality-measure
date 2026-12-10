module

public import CatalanCore.Uniform.Decay.Machine.Eval.Chart

@[expose] public section

/-!# DF05 pw-charts: the T41 gluing companion

`tail_liftAdmissible_glue`: T41 with the tube hand-off: the tail lift tends, at the start of the tail leg,
to EVERY root of the tail disc over the tube's end point (there is exactly one, by `htube`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology

theorem tail_liftAdmissible_glue {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hv : ch.valid S st f (b.toBalls S) cert tail zr tauS = true)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true) :
    ∃ s : SheetLift, f.LiftAdmissible x ((l.at x).restrictTo tail.t₁ 1) s ∧
      ∀ y₁ : ℂ, tail.disc.Contains S y₁ →
        f.poly.eval x (((l.at x).restrictTo tail.t₁ 1).point 0) y₁ = 0 →
        Filter.Tendsto s.y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₁) := by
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
  obtain ⟨yc, hyc, hroot, hsimpl, hform, v, hvW, hvq, hyc1⟩ := chart_branch f.poly Qb.1 x Qb.2 ch.e ch.k (by omega)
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
  refine ⟨⟨y, value, phase⟩, ?_, ?_⟩
  swap
  · -- the gluing
    intro y₁ hy₁d hy₁r
    have hτsT : τs ∈ Tset := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
    have hz1 : (l.at x).point t₁ = cpt x ch.a + cpt x ch.kap * τs ^ ch.e := by rw [hτs]; ring
    have hy1 : f.poly.eval x ((l.at x).point t₁) (cpt x ch.y0 + τs ^ ch.k * v) = 0 := by
      have := hblow τs v hτs0
      rw [hvq, mul_zero] at this
      rw [hz1]; exact this.symm
    have hhand := EndChart.wDisc?_spec hwd
    have hy1disc : tail.disc.Contains S (cpt x ch.y0 + τs ^ ch.k * v) :=
      fballSubset_sound hS hhand
        (FBall.add_sound (cexprEvalBall_sound hS hxs ch.y0)
          (FBall.mul_sound hS (FBall.pow_sound hS hτsc ch.k) hvW))
    have huniq := (krawczykDisc_sound hS hxs
      (LegSpec.pieceBall_sound hS l hxs tail.t₀ tail.t₁ (t := t₁) ⟨ht01.le, le_rfl⟩) htube).1
    have hp0 : l'.point 0 = (l.at x).point t₁ := by rw [hpt]; simp [tt]
    have hy₁r' : f.poly.eval x ((l.at x).point t₁) y₁ = 0 := by rw [← hp0]; exact hy₁r
    have hy₁eq : y₁ = yc t₁ := by
      rw [hyc1]; exact huniq.unique ⟨hy₁d, hy₁r'⟩ ⟨hy1disc, hy1⟩
    rw [hy₁eq]
    have hcw : ContinuousWithinAt yc (Set.Ico t₁ 1) t₁ := hyc t₁ ⟨le_rfl, ht1⟩
    have htt : Filter.Tendsto tt (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin t₁ (Set.Ico t₁ 1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 : Filter.Tendsto tt (nhds 0) (nhds (tt 0)) := httc.continuousAt.tendsto
        have h0 : tt 0 = t₁ := by simp [tt]
        rw [h0] at h1; exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with u hu using httI u hu
    exact hcw.tendsto.comp htt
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

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.tail_liftAdmissible_glue
