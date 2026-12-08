module

public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndRows
public import CatalanCore.Uniform.Decay.Machine.Eval.RayHandoff

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 chart end, step C: the end at infinity

A ray `z = a + t d` is a chord of the inverted curve (`rayInverted`, `rayChord`); its end chart is a chord chart
of the inverted form, `chart_family` applies verbatim to the lifts `rayLift`, and in the chart radius `ρ`
the leg parameter is `T = T₁ ρ^{-e}` (`T₁ = invT w₀ tail.t₁`), the leg point `a + (d T₁) ρ^{-e}`: the rows are
those of `row0_exp`/`rowk_exp` with `s = -e`. -/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology MeasureTheory intervalIntegral
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormDifferential ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine.Eval

theorem hasDerivAt_invT {w₀ : ℚ} (hw₀ : 0 < w₀) {u : ℝ} (hu : u < 1) :
    HasDerivAt (invT w₀) ((w₀ : ℝ) / (invW w₀ u) ^ 2) u := by
  have hw := (invW_pos hw₀ hu).ne'
  have h : HasDerivAt (fun u : ℝ => invW w₀ u) (-(w₀ : ℝ)) u := by
    unfold invW
    simpa using ((hasDerivAt_id u).const_sub 1).const_mul (w₀ : ℝ)
  have := h.inv hw
  refine this.congr_deriv ?_
  rw [neg_neg]

theorem invT_tOf {w₀ : ℚ} {e : ℕ} {u₁ c : ℝ} (hc : c = 1 - u₁) (ρ : ℝ) :
    invT w₀ (tOf e c ρ) = invT w₀ u₁ * ρ ^ (-(e : ℤ)) := by
  unfold invT invW tOf
  have h1 : (w₀ : ℝ) * (1 - (1 - c * ρ ^ e)) = (w₀ : ℝ) * (1 - u₁) * ρ ^ e := by rw [hc]; ring
  rw [h1, zpow_neg, zpow_natCast, mul_inv]

set_option maxHeartbeats 6400000 in
/-- The end at infinity, differential `F' dz`. -/
theorem ray_end_phaseDerivative {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) (a d : ClosedFormComplexExpr n) (κ : ℤ) {w₀ : ℚ} (hw₀ : 0 < w₀)
    {l : LegSpec n} (hl : l.shape = LegShape.ray) (hla : l.start = a) (hld : l.finish = d)
    {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    (htd : TailData S ch (LegSpec.rayChord w₀) (b.toBalls S) tail zr tauS)
    (hvalid : ch.valid S st (f.rayInverted a d κ) (b.toBalls S) cert tail zr tauS = true)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S (f.rayInverted a d κ).poly (b.toBalls S)
      ((LegSpec.rayChord w₀ : LegSpec n).pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hdisc : ∀ x, b.Mem x → ∀ u ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁,
      tail.disc.Contains S ((s x).y (invT w₀ u) * ((invW w₀ u : ℝ) : ℂ) ^ κ))
    (hyt : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y (invT w₀ tail.t₁)) (ParamDiff.pbox b) x)
    (hut : ∀ x, b.Mem x →
      DifferentiableWithinAt ℝ (fun x' => (s x').value (invT w₀ tail.t₁)) (ParamDiff.pbox b) x)
    (hfin : ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (invT w₀ tail.t₁)..(1 / ε),
        f.density x ClosedFormDifferential.phaseDerivative (l.at x) (s x) t) P r L)
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (invT w₀ tail.t₁)..(1 / ε),
      f.density x' ClosedFormDifferential.phaseDerivative (l.at x') (s x') t) (ParamDiff.pbox b) x₀ := by
  classical
  have ht0 : (tail.t₀ : ℝ) < 1 := lt_trans ht01 ht1
  have hint : ∀ x, (l.at x).interior = Set.Ioi 0 := fun x => by
    unfold Leg.interior LegSpec.at
    simp [hl]
  have hptR : ∀ x (t : ℝ), (l.at x).point t = cpt x a + cpt x d * (t : ℂ) := fun x t => by
    rw [LegSpec.at_point_ray l x hl t, hla, hld]
  have hvelR : ∀ x, (l.at x).velocity = cpt x d := fun x => by
    rw [LegSpec.at_velocity_ray l x hl, hld]
  have hT0 : 0 < invT w₀ (tail.t₀ : ℝ) := invT_pos hw₀ ht0
  have hsc : ∀ x, b.Mem x → ContinuousOn (s x).y (Set.Ioi (invT w₀ (tail.t₀ : ℝ))) := fun x hx =>
    ((hadm x hx).1).mono (by rw [hint]; exact fun T hT => lt_trans hT0 hT)
  have hs : ∀ x, b.Mem x → ∀ T : ℝ, invT w₀ (tail.t₀ : ℝ) < T →
      f.poly.eval x (cpt x a + cpt x d * (T : ℂ)) ((s x).y T) = 0 ∧
      (f.poly.pder .y).eval x (cpt x a + cpt x d * (T : ℂ)) ((s x).y T) ≠ 0 := fun x hx T hT => by
    have := (hadm x hx).2.1 T (by rw [hint]; exact lt_trans hT0 hT)
    rw [hptR] at this
    exact ⟨this.1, this.2.1⟩
  obtain ⟨B, F, q, hBmem, hBsub, hx₀B, hFC, he0, hvel', hpt', hid'⟩ :=
    chart_family hS (f.rayInverted a d κ) st b htd hvalid ht01 ht1 htube (fun x => rayLift w₀ κ (s x))
      (fun x hx => rayLift_cont hw₀ κ ht0 (s x) (hsc x hx))
      (fun x hx => rayLift_hs f a d κ x hw₀ ht0 (s x) (hs x hx)) hdisc hx₀
      ((hyt x₀ hx₀).mul continuousWithinAt_const)
  set u₁ : ℝ := (tail.t₁ : ℝ) with hu₁
  set c : ℝ := 1 - u₁ with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hct : c = 1 - u₁ := rfl
  set T₁ : ℝ := invT w₀ u₁ with hT₁def
  have hT₁ : 0 < T₁ := invT_pos hw₀ ht1
  have hc' : 0 < 1 / T₁ := one_div_pos.mpr hT₁
  set Wf : (Fin n → ℝ) → ℂ := fun x => cpt x d * ((T₁ : ℝ) : ℂ) with hWf
  set Lrow : (Fin n → ℝ) → ℂ := fun x =>
    -((s x).value T₁ * Wf x + Wf x * cumC F q (-(-(ch.e : ℤ))).toNat x (-(-(ch.e : ℤ))) -
      (Wf x * (F.τs x ^ ch.e)) * cumC F (q + ch.e) 0 x 0) +
      ((-((Wf x * (F.τs x ^ ch.e)) * cumD F (q + ch.e) x 0)) / (ch.e : ℂ)) * (Real.log (1 / T₁) : ℂ) with hLrow
  have hEq : ∀ x ∈ B, (finitePart fun ε : ℝ => ∫ t in T₁..(1 / ε),
      f.density x ClosedFormDifferential.phaseDerivative (l.at x) (s x) t) = Lrow x := by
    intro x hx
    have hxP := hBsub hx
    have hxF : x ∈ F.C := by rw [hFC]; exact hx
    have hτ0 : F.τs x ≠ 0 := F.hτ0 x hxF
    have hvalD : ∀ T : ℝ, 0 < T → HasDerivAt (s x).value
        (f.secondDerivative.value x (cpt x a + cpt x d * (T : ℂ)) ((s x).y T) * cpt x d) T := fun T hT => by
      have := (hadm x hxP).2.2.1 T (by rw [hint]; exact hT)
      rwa [hptR, hvelR] at this
    have hΦc : ContinuousOn (fun u => (s x).value (invT w₀ u)) (Set.Ico u₁ 1) := fun u hu => by
      have h1 := (hvalD _ (invT_pos hw₀ hu.2)).continuousAt
      have h2 : ContinuousAt (invT w₀) u := (hasDerivAt_invT hw₀ hu.2).continuousAt
      exact (h1.comp h2).continuousWithinAt
    have hΦd : ∀ u ∈ Set.Ioo u₁ 1, HasDerivAt (fun u => (s x).value (invT w₀ u))
        ((f.rayInverted a d κ).secondDerivative.value x (((LegSpec.rayChord w₀ : LegSpec n).at x).point u)
          ((rayLift w₀ κ (s x)).y u) * (((LegSpec.rayChord w₀ : LegSpec n).at x).velocity)) u := by
      intro u hu
      have h1 := (hvalD _ (invT_pos hw₀ hu.2)).scomp u (hasDerivAt_invT hw₀ hu.2)
      rw [ray_density_eq f a d κ x hw₀ (s x) hu.2]
      refine h1.congr_deriv ?_
      simp only [Complex.real_smul]
      push_cast
      ring
    obtain ⟨hvc, hvd, hv1⟩ := chord_pull_ode he0 hc hct hΦc hΦd (fun t ht => hid' x hx t ht)
    have hs0 : (-(ch.e : ℤ)) ≠ 0 := by
      have : (ch.e : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
      omega
    have hM : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (-(ch.e : ℤ)) =
        (F.τs x ^ ch.e) * lauG (q + ch.e) (F.body x) (F.τs x) ρ := by
      intro ρ hρ
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
      simp only [lauG, zpow_neg, zpow_natCast]
      rw [pow_add, mul_pow]
      field_simp
      ring
    obtain ⟨cc, dd, hExp, hc0, hd0, -, -⟩ := row0_exp F F hxF hxF q (q + ch.e) hs0 ((F.τs x) ^ ch.e) (Wf x)
      ((s x).value T₁) hvc hvd (by rw [hv1]) hM
    have hG : ContinuousOn (fun t => f.density x ClosedFormDifferential.phaseDerivative (l.at x) (s x) t)
        (Set.Ici T₁) := by
      intro t ht
      have := (hvalD t (lt_of_lt_of_le hT₁ ht)).continuousAt
      have h2 : ContinuousAt (fun t => (s x).value t * (l.at x).velocity) t :=
        this.mul continuousAt_const
      exact h2.continuousWithinAt
    have hI : ∀ ε : ℝ, 0 < ε → ε < 1 / T₁ → (∫ t in T₁..(1 / ε),
        f.density x ClosedFormDifferential.phaseDerivative (l.at x) (s x) t) =
        -(∫ ρ in ((ε / (1 / T₁)) ^ ((ch.e : ℝ)⁻¹))..1,
          (fun ρ => (s x).value (invT w₀ (tOf ch.e c ρ))) ρ *
            (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1))) := by
      intro ε hε0 hεc
      rw [ray_cov he0 hT₁ hG hε0 hεc, ← intervalIntegral.integral_neg]
      obtain ⟨r0, r1, -⟩ := cutRadius he0 (div_pos hε0 hc') ((div_lt_one hc').mpr hεc)
      refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
      rw [Set.uIcc_of_le r1.le] at hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le r0 hρ.1
      simp only [rayPull, CurveForm.density, invT_tOf hct ρ, hvelR, hWf, hT₁def]
      push_cast
      ring
    have hfp := finitePart_of_exp he0 hc' hExp hI (hfin x hxP)
    rw [hfp, hc0, hd0]
  have hF0 : x₀ ∈ F.C := by rw [hFC]; exact hx₀B
  have hdV : DifferentiableWithinAt ℝ (fun x => (s x).value T₁) B x₀ := (hut x₀ hx₀).mono hBsub
  have hdd : DifferentiableWithinAt ℝ (fun x => cpt x d) B x₀ :=
    ((ParamDiff.contDiff_cpt d).differentiable one_ne_zero x₀).differentiableWithinAt
  have hdτ : DifferentiableWithinAt ℝ F.τs B x₀ := by
    have := (F.hτF x₀ hF0).differentiableWithinAt
    rwa [hFC] at this
  have hdW : DifferentiableWithinAt ℝ Wf B x₀ := hdd.mul_const _
  have hdC : ∀ (q' N : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumC F q' N y m) B x₀ := fun q' N m => by
    have := cumC_differentiableWithinAt F q' N hF0 m
    rwa [hFC] at this
  have hdD : ∀ (q' : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumD F q' y m) B x₀ := fun q' m => by
    have := cumD_differentiableWithinAt F q' hF0 m
    rwa [hFC] at this
  have hdL : DifferentiableWithinAt ℝ Lrow B x₀ := by
    simp only [hLrow]
    exact (((hdV.mul hdW).add (hdW.mul (hdC _ _ _))).sub ((hdW.mul (hdτ.pow _)).mul (hdC _ _ _))).neg.add
      ((dwa_div_const ((hdW.mul (hdτ.pow _)).mul (hdD _ _)).neg _).mul_const _)
  have hdL' : DifferentiableWithinAt ℝ Lrow (ParamDiff.pbox b) x₀ := hdL.mono_of_mem_nhdsWithin hBmem
  refine hdL'.congr_of_eventuallyEq ?_ (hEq x₀ hx₀B)
  filter_upwards [hBmem] with x hx using hEq x hx

set_option maxHeartbeats 6400000 in
/-- The end at infinity, differential `z^k F' dz`. -/
theorem ray_end_moment {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (k : ℕ)
    (b : CertifiedParameters n) (a d : ClosedFormComplexExpr n) (κ : ℤ) {w₀ : ℚ} (hw₀ : 0 < w₀)
    {l : LegSpec n} (hl : l.shape = LegShape.ray) (hla : l.start = a) (hld : l.finish = d)
    {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    (htd : TailData S ch (LegSpec.rayChord w₀) (b.toBalls S) tail zr tauS)
    (hvalid : ch.valid S st (f.rayInverted a d κ) (b.toBalls S) cert tail zr tauS = true)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S (f.rayInverted a d κ).poly (b.toBalls S)
      ((LegSpec.rayChord w₀ : LegSpec n).pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hdisc : ∀ x, b.Mem x → ∀ u ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁,
      tail.disc.Contains S ((s x).y (invT w₀ u) * ((invW w₀ u : ℝ) : ℂ) ^ κ))
    (hyt : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y (invT w₀ tail.t₁)) (ParamDiff.pbox b) x)
    (hut : ∀ x, b.Mem x →
      DifferentiableWithinAt ℝ (fun x' => (s x').value (invT w₀ tail.t₁)) (ParamDiff.pbox b) x)
    (hfin : ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (invT w₀ tail.t₁)..(1 / ε),
        f.density x (ClosedFormDifferential.phaseDerivativeMoment k) (l.at x) (s x) t) P r L)
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (invT w₀ tail.t₁)..(1 / ε),
      f.density x' (ClosedFormDifferential.phaseDerivativeMoment k) (l.at x') (s x') t)
      (ParamDiff.pbox b) x₀ := by
  classical
  have ht0 : (tail.t₀ : ℝ) < 1 := lt_trans ht01 ht1
  have hint : ∀ x, (l.at x).interior = Set.Ioi 0 := fun x => by
    unfold Leg.interior LegSpec.at
    simp [hl]
  have hptR : ∀ x (t : ℝ), (l.at x).point t = cpt x a + cpt x d * (t : ℂ) := fun x t => by
    rw [LegSpec.at_point_ray l x hl t, hla, hld]
  have hvelR : ∀ x, (l.at x).velocity = cpt x d := fun x => by
    rw [LegSpec.at_velocity_ray l x hl, hld]
  have hT0 : 0 < invT w₀ (tail.t₀ : ℝ) := invT_pos hw₀ ht0
  have hsc : ∀ x, b.Mem x → ContinuousOn (s x).y (Set.Ioi (invT w₀ (tail.t₀ : ℝ))) := fun x hx =>
    ((hadm x hx).1).mono (by rw [hint]; exact fun T hT => lt_trans hT0 hT)
  have hs : ∀ x, b.Mem x → ∀ T : ℝ, invT w₀ (tail.t₀ : ℝ) < T →
      f.poly.eval x (cpt x a + cpt x d * (T : ℂ)) ((s x).y T) = 0 ∧
      (f.poly.pder .y).eval x (cpt x a + cpt x d * (T : ℂ)) ((s x).y T) ≠ 0 := fun x hx T hT => by
    have := (hadm x hx).2.1 T (by rw [hint]; exact lt_trans hT0 hT)
    rw [hptR] at this
    exact ⟨this.1, this.2.1⟩
  obtain ⟨B, F, q, hBmem, hBsub, hx₀B, hFC, he0, hvel', hpt', hid'⟩ :=
    chart_family hS (f.rayInverted a d κ) st b htd hvalid ht01 ht1 htube (fun x => rayLift w₀ κ (s x))
      (fun x hx => rayLift_cont hw₀ κ ht0 (s x) (hsc x hx))
      (fun x hx => rayLift_hs f a d κ x hw₀ ht0 (s x) (hs x hx)) hdisc hx₀
      ((hyt x₀ hx₀).mul continuousWithinAt_const)
  set u₁ : ℝ := (tail.t₁ : ℝ) with hu₁
  set c : ℝ := 1 - u₁ with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hct : c = 1 - u₁ := rfl
  set T₁ : ℝ := invT w₀ u₁ with hT₁def
  have hT₁ : 0 < T₁ := invT_pos hw₀ ht1
  have hc' : 0 < 1 / T₁ := one_div_pos.mpr hT₁
  set Wf : (Fin n → ℝ) → ℂ := fun x => cpt x d * ((T₁ : ℝ) : ℂ) with hWf
  set SS : (Fin n → ℝ) → ℕ → ℂ := fun x m => (F.τs x ^ ch.e) ^ m with hSS
  set Lrow : (Fin n → ℝ) → ℂ := fun x =>
    -((s x).value T₁ * (((cpt x a + Wf x) ^ (k + 1) - (cpt x a) ^ (k + 1)) / ((k : ℂ) + 1)) +
      ∑ i ∈ Finset.range (k + 1), ((Wf x) ^ (i + 1) * (cpt x a) ^ (k - i) * (((k + 1).choose (i + 1) : ℕ) : ℂ) /
        ((k : ℂ) + 1)) * (cumC F q ((k + 1) * (-(-(ch.e : ℤ))).toNat) x (-(((i + 1 : ℕ) : ℤ) * (-(ch.e : ℤ)))) -
          SS x (i + 1) * cumC F (q + (i + 1) * ch.e) 0 x 0)) +
      ((-∑ i ∈ Finset.range (k + 1), ((Wf x) ^ (i + 1) * (cpt x a) ^ (k - i) *
        (((k + 1).choose (i + 1) : ℕ) : ℂ) / ((k : ℂ) + 1)) * (SS x (i + 1) * cumD F (q + (i + 1) * ch.e) x 0)) /
        (ch.e : ℂ)) * (Real.log (1 / T₁) : ℂ) with hLrow
  have hEq : ∀ x ∈ B, (finitePart fun ε : ℝ => ∫ t in T₁..(1 / ε),
      f.density x (ClosedFormDifferential.phaseDerivativeMoment k) (l.at x) (s x) t) = Lrow x := by
    intro x hx
    have hxP := hBsub hx
    have hxF : x ∈ F.C := by rw [hFC]; exact hx
    have hτ0 : F.τs x ≠ 0 := F.hτ0 x hxF
    have hvalD : ∀ T : ℝ, 0 < T → HasDerivAt (s x).value
        (f.secondDerivative.value x (cpt x a + cpt x d * (T : ℂ)) ((s x).y T) * cpt x d) T := fun T hT => by
      have := (hadm x hxP).2.2.1 T (by rw [hint]; exact hT)
      rwa [hptR, hvelR] at this
    have hΦc : ContinuousOn (fun u => (s x).value (invT w₀ u)) (Set.Ico u₁ 1) := fun u hu => by
      have h1 := (hvalD _ (invT_pos hw₀ hu.2)).continuousAt
      have h2 : ContinuousAt (invT w₀) u := (hasDerivAt_invT hw₀ hu.2).continuousAt
      exact (h1.comp h2).continuousWithinAt
    have hΦd : ∀ u ∈ Set.Ioo u₁ 1, HasDerivAt (fun u => (s x).value (invT w₀ u))
        ((f.rayInverted a d κ).secondDerivative.value x (((LegSpec.rayChord w₀ : LegSpec n).at x).point u)
          ((rayLift w₀ κ (s x)).y u) * (((LegSpec.rayChord w₀ : LegSpec n).at x).velocity)) u := by
      intro u hu
      have h1 := (hvalD _ (invT_pos hw₀ hu.2)).scomp u (hasDerivAt_invT hw₀ hu.2)
      rw [ray_density_eq f a d κ x hw₀ (s x) hu.2]
      refine h1.congr_deriv ?_
      simp only [Complex.real_smul]
      push_cast
      ring
    obtain ⟨hvc, hvd, hv1⟩ := chord_pull_ode he0 hc hct hΦc hΦd (fun t ht => hid' x hx t ht)
    have hs0 : (-(ch.e : ℤ)) ≠ 0 := by
      have : (ch.e : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
      omega
    have hGi : ∀ i, i < k + 1 → ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
        lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (((i + 1 : ℕ) : ℤ) * (-(ch.e : ℤ))) =
          SS x (i + 1) * lauG (q + (i + 1) * ch.e) (F.body x) (F.τs x) ρ := by
      intro i _ ρ hρ
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
      have hz : (ρ : ℂ) ^ (((i + 1 : ℕ) : ℤ) * (-(ch.e : ℤ))) = (((ρ : ℂ) ^ ch.e) ^ (i + 1))⁻¹ := by
        rw [mul_neg, zpow_neg, ← Nat.cast_mul, zpow_natCast, mul_comm, pow_mul]
      have hz2 : ((ρ : ℂ) * F.τs x) ^ (q + (i + 1) * ch.e) =
          ((ρ : ℂ) * F.τs x) ^ q * (((ρ : ℂ) ^ ch.e) * (F.τs x) ^ ch.e) ^ (i + 1) := by
        rw [pow_add, mul_comm (i + 1) ch.e, pow_mul]
        simp only [mul_pow]
      rw [hz]
      simp only [lauG, hSS]
      rw [hz2]
      field_simp
      simp only [mul_pow]
      ring
    obtain ⟨cc, dd, hExp, hc0, hd0⟩ := rowk_exp F hxF q hs0 k (fun _ => F) (fun m => q + m * ch.e) (SS x)
      (fun i _ => hxF) hGi (cpt x a) (Wf x) ((s x).value T₁) hvc hvd (by rw [hv1])
    have hG : ContinuousOn (fun t => f.density x (ClosedFormDifferential.phaseDerivativeMoment k)
        (l.at x) (s x) t) (Set.Ici T₁) := by
      intro t ht
      have h1 := (hvalD t (lt_of_lt_of_le hT₁ ht)).continuousAt
      have h2 : ContinuousAt (fun t : ℝ => (l.at x).point t ^ k * ((s x).value t * (l.at x).velocity)) t :=
        (((l.at x).continuous_point.continuousAt).pow k).mul (h1.mul continuousAt_const)
      exact h2.continuousWithinAt
    have hI : ∀ ε : ℝ, 0 < ε → ε < 1 / T₁ → (∫ t in T₁..(1 / ε),
        f.density x (ClosedFormDifferential.phaseDerivativeMoment k) (l.at x) (s x) t) =
        -(∫ ρ in ((ε / (1 / T₁)) ^ ((ch.e : ℝ)⁻¹))..1,
          (cpt x a + Wf x * (ρ : ℂ) ^ (-(ch.e : ℤ))) ^ k *
            (fun ρ => (s x).value (invT w₀ (tOf ch.e c ρ))) ρ *
            (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1))) := by
      intro ε hε0 hεc
      rw [ray_cov he0 hT₁ hG hε0 hεc, ← intervalIntegral.integral_neg]
      obtain ⟨r0, r1, -⟩ := cutRadius he0 (div_pos hε0 hc') ((div_lt_one hc').mpr hεc)
      refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
      rw [Set.uIcc_of_le r1.le] at hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le r0 hρ.1
      simp only [rayPull, CurveForm.density, invT_tOf hct ρ, hvelR, hptR, hWf, hT₁def]
      push_cast
      ring
    have hfp := finitePart_of_exp he0 hc' hExp hI (hfin x hxP)
    rw [hfp, hc0, hd0]
  have hF0 : x₀ ∈ F.C := by rw [hFC]; exact hx₀B
  have hdV : DifferentiableWithinAt ℝ (fun x => (s x).value T₁) B x₀ := (hut x₀ hx₀).mono hBsub
  have hdd : DifferentiableWithinAt ℝ (fun x => cpt x d) B x₀ :=
    ((ParamDiff.contDiff_cpt d).differentiable one_ne_zero x₀).differentiableWithinAt
  have hda : DifferentiableWithinAt ℝ (fun x => cpt x a) B x₀ :=
    ((ParamDiff.contDiff_cpt a).differentiable one_ne_zero x₀).differentiableWithinAt
  have hdτ : DifferentiableWithinAt ℝ F.τs B x₀ := by
    have := (F.hτF x₀ hF0).differentiableWithinAt
    rwa [hFC] at this
  have hdW : DifferentiableWithinAt ℝ Wf B x₀ := hdd.mul_const _
  have hdSS : ∀ m : ℕ, DifferentiableWithinAt ℝ (fun x => SS x m) B x₀ := fun m => (hdτ.pow ch.e).pow m
  have hdC : ∀ (q' N : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumC F q' N y m) B x₀ := fun q' N m => by
    have := cumC_differentiableWithinAt F q' N hF0 m
    rwa [hFC] at this
  have hdD : ∀ (q' : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumD F q' y m) B x₀ := fun q' m => by
    have := cumD_differentiableWithinAt F q' hF0 m
    rwa [hFC] at this
  have hu : ∀ i : ℕ, DifferentiableWithinAt ℝ (fun x => (Wf x) ^ (i + 1) * (cpt x a) ^ (k - i) *
      (((k + 1).choose (i + 1) : ℕ) : ℂ) / ((k : ℂ) + 1)) B x₀ := fun i =>
    dwa_div_const (((hdW.pow _).mul (hda.pow _)).mul_const _) _
  have hdL : DifferentiableWithinAt ℝ Lrow B x₀ := by
    simp only [hLrow]
    exact ((hdV.mul (dwa_div_const (((hda.add hdW).pow _).sub (hda.pow _)) _)).add
      (DifferentiableWithinAt.fun_sum fun i _ => (hu i).mul ((hdC _ _ _).sub ((hdSS _).mul (hdC _ _ _))))).neg.add
      ((dwa_div_const (DifferentiableWithinAt.fun_sum fun i _ => (hu i).mul ((hdSS _).mul (hdD _ _))).neg _).mul_const _)
  have hdL' : DifferentiableWithinAt ℝ Lrow (ParamDiff.pbox b) x₀ := hdL.mono_of_mem_nhdsWithin hBmem
  refine hdL'.congr_of_eventuallyEq ?_ (hEq x₀ hx₀B)
  filter_upwards [hBmem] with x hx using hEq x hx

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.ray_end_phaseDerivative
#print axioms CatalanCore.Uniform.Decay.Machine.ray_end_moment
