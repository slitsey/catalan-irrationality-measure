module

public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndRay

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 chart end, step D: `F dz` at the end at infinity -/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology MeasureTheory intervalIntegral
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormDifferential ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine.Eval

/-- `d invT / du = T'(ρ) · dρ/du` along the chart radius of an end at infinity. -/
theorem invT_deriv_eq {w₀ : ℚ} (hw₀ : 0 < w₀) {e : ℕ} (he : 0 < e) {u₁ c : ℝ} (hc : c = 1 - u₁) (hcpos : 0 < c)
    {u : ℝ} (hu1 : u < 1) (hu : u₁ ≤ u) :
    (w₀ : ℝ) / (invW w₀ u) ^ 2 =
      (-((e : ℝ) * invT w₀ u₁ * (tailRho e c u) ^ (-(e : ℤ) - 1))) * tailRhoD e c u := by
  have hρ := tailRho_mem he hcpos hc hu hu1
  have hρ0 : tailRho e c u ≠ 0 := hρ.1.ne'
  have h1 := (hasDerivAt_zpow (-(e : ℤ)) (tailRho e c u) (Or.inl hρ0)).scomp u (tailRho_hasDerivAt he hcpos hu1)
  have h2 := h1.const_mul (invT w₀ u₁)
  have h3 : HasDerivAt (fun u' => invT w₀ u₁ * (tailRho e c u') ^ (-(e : ℤ))) _ u := h2
  have h4 : HasDerivAt (invT w₀) _ u := h3.congr_of_eventuallyEq (by
    filter_upwards [Iio_mem_nhds hu1] with u' hu'
    have := invT_tOf (w₀ := w₀) (e := e) hc (tailRho e c u')
    rw [tOf_tailRho he hcpos hu'.le] at this
    exact this)
  have h5 := (hasDerivAt_invT hw₀ hu1).unique h4
  rw [h5]
  simp only [smul_eq_mul]
  push_cast
  ring

set_option maxHeartbeats 6400000 in
/-- The end at infinity, differential `F dz`. -/
theorem ray_end_phase {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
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
    (hvt : ∀ x, b.Mem x →
      DifferentiableWithinAt ℝ (fun x' => (s x').phase (invT w₀ tail.t₁)) (ParamDiff.pbox b) x)
    (hfin : ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (invT w₀ tail.t₁)..(1 / ε),
        f.density x ClosedFormDifferential.phase (l.at x) (s x) t) P r L)
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (invT w₀ tail.t₁)..(1 / ε),
      f.density x' ClosedFormDifferential.phase (l.at x') (s x') t) (ParamDiff.pbox b) x₀ := by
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
  set A0f : (Fin n → ℝ) → ℂ := fun x => (s x).value T₁ * Wf x +
    Wf x * cumC F q ((-(-(ch.e : ℤ))).toNat + ch.e) x (-(-(ch.e : ℤ))) -
      (Wf x * (F.τs x ^ ch.e)) * cumC F (q + ch.e) ch.e x 0 with hA0f
  set Amf : (Fin n → ℝ) → ℂ := fun x => Wf x * cumC F q ((-(-(ch.e : ℤ))).toNat + ch.e) x
    (-(-(ch.e : ℤ)) - (-(ch.e : ℤ))) - (Wf x * (F.τs x ^ ch.e)) * cumC F (q + ch.e) ch.e x (-(-(ch.e : ℤ))) with hAmf
  set D0f : (Fin n → ℝ) → ℂ := fun x => -((Wf x * (F.τs x ^ ch.e)) * cumD F (q + ch.e) x 0) with hD0f
  set A1f : (Fin n → ℝ) → ℂ := fun x => (s x).value T₁ *
    (((cpt x a + Wf x) ^ (1 + 1) - (cpt x a) ^ (1 + 1)) / (((1 : ℕ) : ℂ) + 1)) +
      ∑ i ∈ Finset.range (1 + 1), ((Wf x) ^ (i + 1) * (cpt x a) ^ (1 - i) *
        (((1 + 1).choose (i + 1) : ℕ) : ℂ) / (((1 : ℕ) : ℂ) + 1)) *
          (cumC F q ((1 + 1) * (-(-(ch.e : ℤ))).toNat) x (-(((i + 1 : ℕ) : ℤ) * (-(ch.e : ℤ)))) -
            SS x (i + 1) * cumC F (q + (i + 1) * ch.e) 0 x 0) with hA1f
  set D1f : (Fin n → ℝ) → ℂ := fun x => -∑ i ∈ Finset.range (1 + 1),
    ((Wf x) ^ (i + 1) * (cpt x a) ^ (1 - i) * (((1 + 1).choose (i + 1) : ℕ) : ℂ) / (((1 : ℕ) : ℂ) + 1)) *
      (SS x (i + 1) * cumD F (q + (i + 1) * ch.e) x 0) with hD1f
  set Lrow : (Fin n → ℝ) → ℂ := fun x =>
    -((s x).phase T₁ * Wf x + cpt x a * A0f x + Wf x * Amf x - A1f x) +
      ((cpt x a * D0f x - D1f x) / (ch.e : ℂ)) * (Real.log (1 / T₁) : ℂ) with hLrow
  have hEq : ∀ x ∈ B, (finitePart fun ε : ℝ => ∫ t in T₁..(1 / ε),
      f.density x ClosedFormDifferential.phase (l.at x) (s x) t) = Lrow x := by
    intro x hx
    have hxP := hBsub hx
    have hxF : x ∈ F.C := by rw [hFC]; exact hx
    have hτ0 : F.τs x ≠ 0 := F.hτ0 x hxF
    have hvalD : ∀ T : ℝ, 0 < T → HasDerivAt (s x).value
        (f.secondDerivative.value x (cpt x a + cpt x d * (T : ℂ)) ((s x).y T) * cpt x d) T := fun T hT => by
      have := (hadm x hxP).2.2.1 T (by rw [hint]; exact hT)
      rwa [hptR, hvelR] at this
    have hphD : ∀ T : ℝ, 0 < T → HasDerivAt (s x).phase ((s x).value T * cpt x d) T := fun T hT => by
      have := (hadm x hxP).2.2.2 T (by rw [hint]; exact hT)
      rwa [hvelR] at this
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
    set g' : ℝ → ℂ := fun ρ => (s x).value (invT w₀ (tOf ch.e c ρ)) *
      (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1)) with hg'
    -- the pull-back of the phase
    have hΦc' : ContinuousOn (fun u => (s x).phase (invT w₀ u)) (Set.Ico u₁ 1) := fun u hu => by
      have h1 := (hphD _ (invT_pos hw₀ hu.2)).continuousAt
      have h2 : ContinuousAt (invT w₀) u := (hasDerivAt_invT hw₀ hu.2).continuousAt
      exact (h1.comp h2).continuousWithinAt
    have hΦd' : ∀ u ∈ Set.Ioo u₁ 1, HasDerivAt (fun u => (s x).phase (invT w₀ u))
        ((s x).value (invT w₀ u) * cpt x d * (((w₀ : ℝ) / (invW w₀ u) ^ 2 : ℝ) : ℂ)) u := by
      intro u hu
      have h1 := (hphD _ (invT_pos hw₀ hu.2)).scomp u (hasDerivAt_invT hw₀ hu.2)
      refine h1.congr_deriv ?_
      simp only [Complex.real_smul]
      ring
    obtain ⟨hφc, hφd, hφ1⟩ := chord_pull_ode he0 hc hct hΦc' hΦd' (G := g') (fun t ht => by
      have hρ := tailRho_mem he0 hc hct ht.1 ht.2
      have h1 : tOf ch.e c (tailRho ch.e c t) = t := tOf_tailRho he0 hc ht.2.le
      have h2 := invT_deriv_eq hw₀ he0 hct hc ht.2 ht.1
      simp only [hg', h1, hWf, hT₁def, h2]
      push_cast
      ring)
    have hM : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (-(ch.e : ℤ)) =
        (F.τs x ^ ch.e) * lauG (q + ch.e) (F.body x) (F.τs x) ρ := by
      intro ρ hρ
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
      simp only [lauG, zpow_neg, zpow_natCast]
      rw [pow_add, mul_pow]
      field_simp
      ring
    have hGi : ∀ i, i < 1 + 1 → ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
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
    obtain ⟨c0, d0, h0, hc00, hd00, hcm, hdm⟩ := row0_exp_R F F hxF hxF q (q + ch.e) hs0 ((F.τs x) ^ ch.e)
      (Wf x) ((s x).value T₁) ch.e hvc hvd (by rw [hv1]) hM
    obtain ⟨c1, d1, h1, hc10, hd10⟩ := rowk_exp F hxF q hs0 1 (fun _ => F) (fun m => q + m * ch.e) (SS x)
      (fun i _ => hxF) hGi (cpt x a) (Wf x) ((s x).value T₁) hvc hvd (by rw [hv1])
    obtain ⟨cF, dF, hF, hcF, hdF⟩ := rowF_exp_neg (s := -(ch.e : ℤ)) (by omega) (exp_mono h0 (by omega)) h1
      (cpt x a) (Wf x) ((s x).phase T₁)
    -- the exact form of `J_F`
    have hρc : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ≠ 0 := fun ρ hρ => by exact_mod_cast hρ.1.ne'
    have hzc : ContinuousOn (fun ρ : ℝ => cpt x a + Wf x * (ρ : ℂ) ^ (-(ch.e : ℤ))) (Set.Ioc 0 1) :=
      continuousOn_const.add (continuousOn_const.mul
        ((Complex.continuous_ofReal.continuousOn).zpow₀ _ fun ρ hρ => Or.inl (hρc ρ hρ)))
    have hUpc : ContinuousOn (fun ρ : ℝ => Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1))
        (Set.Ioc 0 1) :=
      continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ _ fun ρ hρ => Or.inl (hρc ρ hρ))
    have hg'c : ContinuousOn g' (Set.Ioc 0 1) := hvc.mul hUpc
    have hU : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ : ℝ => cpt x a + Wf x * (ρ : ℂ) ^ (-(ch.e : ℤ)))
        (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1)) ρ := by
      intro ρ hρ
      have h := ((((hasDerivAt_zpow (-(ch.e : ℤ)) (ρ : ℂ) (Or.inl (hρc ρ ⟨hρ.1, hρ.2.le⟩))).comp_ofReal).const_mul
        (Wf x)).const_add (cpt x a))
      convert h using 1
      ring
    have hJF : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        (∫ ρ in δ..1, (s x).phase (invT w₀ (tOf ch.e c ρ)) *
            (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1))) =
          ((s x).phase T₁ * Wf x) * (δ : ℂ) ^ (0 : ℤ) + (-((s x).phase T₁ * Wf x)) * (δ : ℂ) ^ (-(ch.e : ℤ)) +
            cpt x a * (∫ ρ in δ..1, (s x).value (invT w₀ (tOf ch.e c ρ)) *
              (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1))) +
            Wf x * ((δ : ℂ) ^ (-(ch.e : ℤ)) * ∫ ρ in δ..1, (s x).value (invT w₀ (tOf ch.e c ρ)) *
              (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1))) +
            (-1) * ∫ ρ in δ..1, (cpt x a + Wf x * (ρ : ℂ) ^ (-(ch.e : ℤ))) ^ 1 *
              (s x).value (invT w₀ (tOf ch.e c ρ)) *
              (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1)) := by
      intro δ hδ hδ1
      have h1 := row_ident hδ hδ1 hφc hφd hg'c hzc hU hUpc
      rw [h1, hφ1]
      have hJ1 : ∫ ρ in δ..1, g' ρ * (cpt x a + Wf x * (ρ : ℂ) ^ (-(ch.e : ℤ))) =
          ∫ ρ in δ..1, (cpt x a + Wf x * (ρ : ℂ) ^ (-(ch.e : ℤ))) ^ 1 *
            (s x).value (invT w₀ (tOf ch.e c ρ)) *
            (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1)) := by
        refine intervalIntegral.integral_congr (fun ρ _ => ?_)
        simp only [hg']
        ring
      rw [hJ1]
      simp only [Complex.ofReal_one, one_zpow, zpow_zero, hg']
      ring
    have hFexp : Exp (fun δ => ∫ ρ in δ..1, (s x).phase (invT w₀ (tOf ch.e c ρ)) *
        (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1))) cF dF 1 :=
      exp_congr (fun δ hδ hδ1 => (hJF δ hδ hδ1).symm) (fun m => rfl) (fun m => rfl) hF
    have hG : ContinuousOn (fun t => f.density x ClosedFormDifferential.phase (l.at x) (s x) t)
        (Set.Ici T₁) := by
      intro t ht
      have h1 := (hphD t (lt_of_lt_of_le hT₁ ht)).continuousAt
      have h2 : ContinuousAt (fun t => (s x).phase t * (l.at x).velocity) t := h1.mul continuousAt_const
      exact h2.continuousWithinAt
    have hI : ∀ ε : ℝ, 0 < ε → ε < 1 / T₁ → (∫ t in T₁..(1 / ε),
        f.density x ClosedFormDifferential.phase (l.at x) (s x) t) =
        -(∫ ρ in ((ε / (1 / T₁)) ^ ((ch.e : ℝ)⁻¹))..1, (s x).phase (invT w₀ (tOf ch.e c ρ)) *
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
    have hfp := finitePart_of_exp he0 hc' hFexp hI (hfin x hxP)
    rw [hfp, hcF, hdF, hc00, hcm, hc10, hd00, hdm, hd10]
    simp only [hLrow, hA0f, hAmf, hD0f, hA1f, hD1f]
    ring
  have hF0 : x₀ ∈ F.C := by rw [hFC]; exact hx₀B
  have hdV : DifferentiableWithinAt ℝ (fun x => (s x).value T₁) B x₀ := (hut x₀ hx₀).mono hBsub
  have hdΦ : DifferentiableWithinAt ℝ (fun x => (s x).phase T₁) B x₀ := (hvt x₀ hx₀).mono hBsub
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
  have hu : ∀ i : ℕ, DifferentiableWithinAt ℝ (fun x => (Wf x) ^ (i + 1) * (cpt x a) ^ (1 - i) *
      (((1 + 1).choose (i + 1) : ℕ) : ℂ) / (((1 : ℕ) : ℂ) + 1)) B x₀ := fun i =>
    dwa_div_const (((hdW.pow _).mul (hda.pow _)).mul_const _) _
  have hdA0 : DifferentiableWithinAt ℝ A0f B x₀ := by
    simp only [hA0f]
    exact ((hdV.mul hdW).add (hdW.mul (hdC _ _ _))).sub ((hdW.mul (hdτ.pow _)).mul (hdC _ _ _))
  have hdAm : DifferentiableWithinAt ℝ Amf B x₀ := by
    simp only [hAmf]
    exact (hdW.mul (hdC _ _ _)).sub ((hdW.mul (hdτ.pow _)).mul (hdC _ _ _))
  have hdD0 : DifferentiableWithinAt ℝ D0f B x₀ := by
    simp only [hD0f]
    exact ((hdW.mul (hdτ.pow _)).mul (hdD _ _)).neg
  have hdA1 : DifferentiableWithinAt ℝ A1f B x₀ := by
    simp only [hA1f]
    exact (hdV.mul (dwa_div_const (((hda.add hdW).pow _).sub (hda.pow _)) _)).add
      (DifferentiableWithinAt.fun_sum fun i _ => (hu i).mul ((hdC _ _ _).sub ((hdSS _).mul (hdC _ _ _))))
  have hdD1 : DifferentiableWithinAt ℝ D1f B x₀ := by
    simp only [hD1f]
    exact (DifferentiableWithinAt.fun_sum fun i _ => (hu i).mul ((hdSS _).mul (hdD _ _))).neg
  have hdL : DifferentiableWithinAt ℝ Lrow B x₀ := by
    simp only [hLrow]
    exact (((hdΦ.mul hdW).add (hda.mul hdA0)).add (hdW.mul hdAm) |>.sub hdA1).neg.add
      ((dwa_div_const ((hda.mul hdD0).sub hdD1) _).mul_const _)
  have hdL' : DifferentiableWithinAt ℝ Lrow (ParamDiff.pbox b) x₀ := hdL.mono_of_mem_nhdsWithin hBmem
  refine hdL'.congr_of_eventuallyEq ?_ (hEq x₀ hx₀B)
  filter_upwards [hBmem] with x hx using hEq x hx

#print axioms CatalanCore.Uniform.Decay.Machine.ray_end_phase

end CatalanCore.Uniform.Decay.Machine
