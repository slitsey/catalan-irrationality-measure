module

public import CatalanCore.Uniform.Decay.Machine.Eval.Chart
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartBody
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartCov

@[expose] public section

/-!# DF05 pw-assemble: T9, the Hadamard finite part of the chart tail (any ramification)

Building blocks (all built, no sorry): `chart_root_balls` (exact Taylor coefficients of the branch on balls),
`isTaylor_eval`, `isTaylor_div` (body), `cauchy_taylor` (remainder), `tail_alg` + `tail_cov` (the substitution),
`laurent_finite_part` (the finite part), `tailFPBall_sound` + `tailErrRad_sound` (the ball formula).

Group D (pw-t9): the glue. Curve-free lemmas first (`nat_balance`, `tail_integrand`, `tail_fp_abstract`,
`body_analytic`, `tail_lift_eq`, ball-series helpers), then `finitePart_chart`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval

/-! ## Small algebra -/

theorem nat_balance {Nn Nd e q extra : ℕ} (he : 1 ≤ e) {m0 : ℤ}
    (hm0 : m0 = (Nn : ℤ) + (e : ℤ) - 1 - (Nd : ℤ)) (hq : q = (-m0).toNat)
    (hx : extra = (m0 + (q : ℤ)).toNat) : Nn + (e - 1) + q = Nd + extra := by
  have h1 := Int.toNat_eq_max (-m0)
  have h2 := Int.toNat_eq_max (m0 + (q : ℤ))
  rw [← hq] at h1
  rw [← hx] at h2
  omega

theorem coeff_shift_scale (c : ℂ) (m : ℕ) (G : PowerSeries ℂ) (j : ℕ) :
    PowerSeries.coeff j (((Polynomial.C c * Polynomial.X ^ m : Polynomial ℂ) : PowerSeries ℂ) * G) =
      c * (if m ≤ j then PowerSeries.coeff (j - m) G else 0) := by
  rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']

/-- Chart series of the coefficients of a curve polynomial along a power series `b`. -/
noncomputable abbrev chartSer {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) (b : ℕ → ℂ) : PowerSeries ℂ :=
  evalSeries (fun k => ((CFP.toPolynomial (P.coeffAt k) x : Polynomial ℂ) : PowerSeries ℂ)) P.deg
    (PowerSeries.mk b)

/-! ## Ball series helpers -/

theorem Eval.BSeries.inv?_len {S : ℕ} {A I : BSeries} (h : BSeries.inv? S A = some I) :
    I.len = A.len := by
  unfold BSeries.inv? at h
  cases hh : A.coeffs.head? with
  | none => rw [hh] at h; simp at h
  | some a0 =>
    rw [hh] at h
    dsimp only at h
    cases hi : FBall.inv? S a0 with
    | none => rw [hi] at h; simp at h
    | some i0 =>
      rw [hi] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact BSeries.length_invAux S A i0 A.len

theorem Eval.BSeries.padTo_contains {S K : ℕ} {l : List FBall} (hl : l.length = K) {a : ℕ → ℂ}
    (h : ∀ j, j < K → (l.getD j FBall.zero).Contains S (a j)) : (BSeries.padTo K l).Contains S a := by
  intro j hj
  have hlen := BSeries.padTo_len (K := K) (l := l) hl.le
  have hjK : j < K := by omega
  have : (BSeries.padTo K l).get j = l.getD j FBall.zero := by
    simp only [BSeries.padTo, BSeries.get, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [hl]; exact hjK)]
  rw [this]
  exact h j hjK

/-! ## Evaluation of a curve polynomial along a branch -/

theorem curvePoly_eval_sum {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) (τ y : ℂ) :
    P.eval x τ y = ∑ k ∈ Finset.range (P.deg + 1), (CFP.toPolynomial (P.coeffAt k) x).eval τ * y ^ k := by
  rw [P.eval_eq_range x τ y]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  simp only [toPolynomial_eval, CurvePoly.cval, CurvePoly.coeffAt, dif_pos hk']

theorem curvePoly_eval_differentiableOn {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) {w : ℂ → ℂ} {s : Set ℂ}
    (hw : DifferentiableOn ℂ w s) : DifferentiableOn ℂ (fun τ => P.eval x τ (w τ)) s := by
  have h : (fun τ => P.eval x τ (w τ)) = fun τ =>
      ∑ k ∈ Finset.range (P.deg + 1), (CFP.toPolynomial (P.coeffAt k) x).eval τ * w τ ^ k :=
    funext fun τ => curvePoly_eval_sum P x τ (w τ)
  rw [h]
  exact DifferentiableOn.fun_sum (fun k _ =>
    ((CFP.toPolynomial (P.coeffAt k) x).differentiable.differentiableOn).mul (hw.pow k))

theorem curvePoly_eval_continuousOn {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) {w : ℂ → ℂ} {s : Set ℂ}
    (hw : ContinuousOn w s) : ContinuousOn (fun τ => P.eval x τ (w τ)) s := by
  have h : (fun τ => P.eval x τ (w τ)) = fun τ =>
      ∑ k ∈ Finset.range (P.deg + 1), (CFP.toPolynomial (P.coeffAt k) x).eval τ * w τ ^ k :=
    funext fun τ => curvePoly_eval_sum P x τ (w τ)
  rw [h]
  exact continuousOn_finsetSum _ (fun k _ =>
    ((CFP.toPolynomial (P.coeffAt k) x).continuous.continuousOn).mul (hw.pow k))

/-- The analytic body of the chart integrand: continuous on the closed disc, holomorphic inside, with the
Taylor coefficients of `p · ν / δ`. -/
theorem body_analytic {n : ℕ} (x : Fin n → ℝ) (bn bd : CurvePoly n) (p : Polynomial ℂ) {R : ℝ} (hR : 0 < R)
    {w : ℂ → ℂ} {b : ℕ → ℂ} (hwc : ContinuousOn w (Metric.closedBall 0 R))
    (hwd : DifferentiableOn ℂ w (Metric.ball 0 R)) (hwt : IsTaylor w b)
    (hbd0 : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, bd.eval x τ (w τ) ≠ 0) :
    ContinuousOn (fun τ => p.eval τ * (bn.eval x τ (w τ) / bd.eval x τ (w τ))) (Metric.closedBall 0 R) ∧
    DifferentiableOn ℂ (fun τ => p.eval τ * (bn.eval x τ (w τ) / bd.eval x τ (w τ))) (Metric.ball 0 R) ∧
    IsTaylor (fun τ => p.eval τ * (bn.eval x τ (w τ) / bd.eval x τ (w τ)))
      (fun j => PowerSeries.coeff j ((p : PowerSeries ℂ) * (chartSer bn x b * (chartSer bd x b)⁻¹))) ∧
    PowerSeries.constantCoeff (chartSer bd x b) ≠ 0 := by
  have hmem0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by simp [hR.le]
  have hNd : DifferentiableOn ℂ (fun τ => bn.eval x τ (w τ)) (Metric.ball 0 R) :=
    curvePoly_eval_differentiableOn bn x hwd
  have hDd : DifferentiableOn ℂ (fun τ => bd.eval x τ (w τ)) (Metric.ball 0 R) :=
    curvePoly_eval_differentiableOn bd x hwd
  have hNc : ContinuousOn (fun τ => bn.eval x τ (w τ)) (Metric.closedBall 0 R) :=
    curvePoly_eval_continuousOn bn x hwc
  have hDc : ContinuousOn (fun τ => bd.eval x τ (w τ)) (Metric.closedBall 0 R) :=
    curvePoly_eval_continuousOn bd x hwc
  have hquot_c : ContinuousOn (fun τ => bn.eval x τ (w τ) / bd.eval x τ (w τ)) (Metric.closedBall 0 R) :=
    hNc.div hDc hbd0
  have hquot_d : DifferentiableOn ℂ (fun τ => bn.eval x τ (w τ) / bd.eval x τ (w τ)) (Metric.ball 0 R) :=
    hNd.div hDd (fun τ hτ => hbd0 τ (Metric.ball_subset_closedBall hτ))
  have hpc : ContinuousOn (fun τ => p.eval τ) (Metric.closedBall 0 R) := p.continuous.continuousOn
  have hpd : DifferentiableOn ℂ (fun τ => p.eval τ) (Metric.ball 0 R) := p.differentiable.differentiableOn
  have hDt : IsTaylor (fun τ => bd.eval x τ (w τ)) (fun j => PowerSeries.coeff j (chartSer bd x b)) :=
    isTaylor_eval bd x hwt
  have hNt : IsTaylor (fun τ => bn.eval x τ (w τ)) (fun j => PowerSeries.coeff j (chartSer bn x b)) :=
    isTaylor_eval bn x hwt
  have hDcat : ContinuousAt (fun τ => bd.eval x τ (w τ)) 0 :=
    hDc.continuousAt (Metric.closedBall_mem_nhds 0 hR)
  have hD0 : bd.eval x 0 (w 0) ≠ 0 := hbd0 0 hmem0
  have hNev : ∀ᶠ τ in nhds (0 : ℂ), DifferentiableAt ℂ (fun τ => bn.eval x τ (w τ)) τ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with τ hτ
    exact (hNd τ hτ).differentiableAt (Metric.isOpen_ball.mem_nhds hτ)
  have hDev : ∀ᶠ τ in nhds (0 : ℂ), DifferentiableAt ℂ (fun τ => bd.eval x τ (w τ)) τ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with τ hτ
    exact (hDd τ hτ).differentiableAt (Metric.isOpen_ball.mem_nhds hτ)
  have hdiv := isTaylor_div hNt hDt hDcat hD0 hNev hDev
  refine ⟨hpc.mul hquot_c, hpd.mul hquot_d, (Eval.isTaylor_polySeries p).mul hdiv, ?_⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, IsTaylor.zero_coeff hDt hDcat]
  exact hD0

/-! ## The chart lift on the tail -/

/-- The tracked lift on `[t₁, 1)` is the chart branch `y0 + τ^k w(τ)` at `τ = ρ(t) τs`. -/
theorem tail_lift_eq {n : ℕ} (P Q : CurvePoly n) (x : Fin n → ℝ) (N e k : ℕ) (he : 1 ≤ e) (a κ y0 : ℂ)
    (hblow : ∀ τ w : ℂ, τ ≠ 0 → τ ^ N * Q.eval x τ w = P.eval x (a + κ * τ ^ e) (y0 + τ ^ k * w))
    {Rr : ℝ} {w : ℂ → ℂ} (hwc : ContinuousOn w (Metric.closedBall 0 Rr))
    (hwr : ∀ τ ∈ Metric.closedBall (0 : ℂ) Rr, Q.eval x τ (w τ) = 0)
    {τs : ℂ} (hτs : τs ≠ 0) (hτsR : ‖τs‖ ≤ Rr)
    {z : ℝ → ℂ} (hzc : Continuous z) {t₁ : ℝ} (ht₁ : t₁ < 1)
    (hz : ∀ t, z t = a + κ * τs ^ e * (((1 - t) / (1 - t₁) : ℝ) : ℂ))
    {s : ℝ → ℂ} {t₀ : ℝ} (ht₀ : t₀ < t₁) (hsc : ContinuousOn s (Set.Ioo t₀ 1))
    (hsroot : ∀ t ∈ Set.Ioo t₀ 1, P.eval x (z t) (s t) = 0)
    (hsimple : ∀ t ∈ Set.Ioo t₀ 1, (P.pder .y).eval x (z t) (s t) ≠ 0)
    (h0 : s t₁ = y0 + τs ^ k * w τs) :
    ∀ t ∈ Set.Ico t₁ 1, s t = y0 + (((tailRho e (1 - t₁) t : ℝ) : ℂ) * τs) ^ k *
      w (((tailRho e (1 - t₁) t : ℝ) : ℂ) * τs) := by
  classical
  have hsub : 0 < 1 - t₁ := by linarith
  have hρc : Continuous (tailRho e (1 - t₁)) := by
    show Continuous fun t : ℝ => ((1 - t) / (1 - t₁)) ^ ((e : ℝ)⁻¹)
    exact (Real.continuous_rpow_const (by positivity)).comp (by fun_prop)
  have hρmem : ∀ t ∈ Set.Ico t₁ 1, tailRho e (1 - t₁) t ∈ Set.Ioc (0 : ℝ) 1 := fun t ht =>
    tailRho_mem (by omega) hsub rfl ht.1 ht.2
  have hρe : ∀ t, t < 1 → (tailRho e (1 - t₁) t) ^ e = (1 - t) / (1 - t₁) := fun t ht =>
    Real.rpow_inv_natCast_pow (div_nonneg (by linarith) hsub.le) (by omega)
  have hτc : Continuous fun t : ℝ => ((tailRho e (1 - t₁) t : ℝ) : ℂ) * τs :=
    (Complex.continuous_ofReal.comp hρc).mul continuous_const
  have hτball : ∀ t ∈ Set.Ico t₁ 1,
      (((tailRho e (1 - t₁) t : ℝ) : ℂ) * τs) ∈ Metric.closedBall (0 : ℂ) Rr := by
    intro t ht
    have hm := hρmem t ht
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm.1]
    calc tailRho e (1 - t₁) t * ‖τs‖ ≤ 1 * ‖τs‖ := mul_le_mul_of_nonneg_right hm.2 (norm_nonneg _)
      _ ≤ Rr := by linarith
  have hyc : ContinuousOn (fun t : ℝ => y0 + (((tailRho e (1 - t₁) t : ℝ) : ℂ) * τs) ^ k *
      w (((tailRho e (1 - t₁) t : ℝ) : ℂ) * τs)) (Set.Ico t₁ 1) :=
    continuousOn_const.add (((hτc.pow k).continuousOn).mul
      (hwc.comp hτc.continuousOn (fun t ht => hτball t ht)))
  have hz' : ∀ t, t < 1 → z t = a + κ * (((tailRho e (1 - t₁) t : ℝ) : ℂ) * τs) ^ e := by
    intro t ht
    rw [hz t, mul_pow, ← Complex.ofReal_pow, hρe t ht]; ring
  have hycroot : ∀ t ∈ Set.Ico t₁ 1, P.eval x (z t) (y0 + (((tailRho e (1 - t₁) t : ℝ) : ℂ) * τs) ^ k *
      w (((tailRho e (1 - t₁) t : ℝ) : ℂ) * τs)) = 0 := by
    intro t ht
    have hτne : (((tailRho e (1 - t₁) t : ℝ) : ℂ) * τs) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (hρmem t ht).1.ne') hτs
    have h1 := hblow _ (w (((tailRho e (1 - t₁) t : ℝ) : ℂ) * τs)) hτne
    rw [hwr _ (hτball t ht), mul_zero] at h1
    rw [hz' t ht.2]
    exact h1.symm
  have hJsub : Set.Ico t₁ 1 ⊆ Set.Ioo t₀ 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hρt₁ : tailRho e (1 - t₁) t₁ = 1 := by
    show ((1 - t₁) / (1 - t₁)) ^ ((e : ℝ)⁻¹) = 1
    rw [div_self hsub.ne', Real.one_rpow]
  have h0' : s t₁ = y0 + (((tailRho e (1 - t₁) t₁ : ℝ) : ℂ) * τs) ^ k *
      w (((tailRho e (1 - t₁) t₁ : ℝ) : ℂ) * τs) := by
    rw [hρt₁]; simpa using h0
  exact CurvePoly.branch_eq P x hzc isPreconnected_Ico (hsc.mono hJsub) hyc
    (fun t ht => hsroot t (hJsub ht)) hycroot (fun t ht => hsimple t (hJsub ht)) (t₀ := t₁)
    ⟨le_rfl, ht₁⟩ h0'

/-! ## The integrand in the chart variable -/

theorem tail_integrand {e Nn Nd q extra : ℕ} (he : 1 ≤ e) (hnat : Nn + (e - 1) + q = Nd + extra)
    {c t : ℝ} (hc : 0 < c) (ht : t < 1) {τs κ N D numV denV vel : ℂ} (hτ : τs ≠ 0) (hD : D ≠ 0)
    {body : ℂ → ℂ}
    (hnum : numV = (((tailRho e c t : ℝ) : ℂ) * τs) ^ Nn * N)
    (hden : denV = (((tailRho e c t : ℝ) : ℂ) * τs) ^ Nd * D)
    (hvel : vel = -(κ * τs ^ e) / (c : ℂ))
    (hbody : body (((tailRho e c t : ℝ) : ℂ) * τs) =
      (((tailRho e c t : ℝ) : ℂ) * τs) ^ extra * ((e : ℂ) * κ) * (N / D)) :
    numV / denV * vel = (tailRhoD e c t : ℂ) * lauG q body τs (tailRho e c t) := by
  have hu : 0 < (1 - t) / c := div_pos (by linarith) hc
  have hρ : 0 < tailRho e c t := Real.rpow_pos_of_pos hu _
  have key := tail_alg he hnat hτ hρ hc hD (κ := κ) (bn := N)
  have hrhoD : tailRhoD e c t = (-1 / c) * (1 / (e : ℝ)) * (tailRho e c t / (tailRho e c t) ^ e) := by
    have h1 : ((1 - t) / c) ^ ((e : ℝ)⁻¹ - 1) = ((1 - t) / c) ^ ((e : ℝ)⁻¹) / ((1 - t) / c) :=
      Real.rpow_sub_one hu.ne' _
    have h2 : (((1 - t) / c) ^ ((e : ℝ)⁻¹)) ^ e = (1 - t) / c :=
      Real.rpow_inv_natCast_pow hu.le (by omega)
    unfold tailRhoD tailRho
    rw [h1, h2]
    ring
  subst hnum hden hvel
  unfold lauG
  rw [hbody, key, hrhoD]

/-! ## The analytic assembly: finite part of the tail from the body's Taylor data -/

theorem tail_fp_abstract {e : ℕ} (he : 0 < e) {t₁ c : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) {q K : ℕ}
    (hqK : q ≤ K) (b : ℕ → ℂ) {τs : ℂ} (hτ : τs ≠ 0) {R Mr : ℝ} (hR : 0 < R) (hMr : 0 ≤ Mr)
    (hτR : ‖τs‖ ≤ R / 2) {body : ℂ → ℂ} (hbc : ContinuousOn body (Metric.closedBall 0 R))
    (hbrem : ∀ τ : ℂ, ‖τ‖ ≤ R / 2 →
      ‖body τ - ∑ i ∈ Finset.range K, b i * τ ^ i‖ ≤ 2 * Mr * (‖τ‖ / R) ^ K)
    {G : ℝ → ℂ}
    (hG : ∀ t ∈ Set.Ico t₁ 1, G t = (tailRhoD e c t : ℂ) * lauG q body τs (tailRho e c t)) :
    ∃ (P : Polynomial ℂ) (r L E : ℂ),
      HasFinitePartE e (fun ε : ℝ => ∫ t in t₁..(1 - ε), G t) P r L ∧
      L = (lauConst q (lauCoefA q b τs) - ∑ j ∈ Finset.Ico q K, lauBeta q b τs j / ((j + 1 - q : ℕ) : ℂ)
          - (lauLogCoeff q (lauCoefA q b τs) / e) * (Real.log c : ℂ)) + E ∧
      ‖E‖ ≤ (2 * Mr / R ^ K) * ‖τs‖ ^ (K + 1 - q) / ((K - q + 1 : ℕ) : ℝ) := by
  classical
  have hρτ : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ‖(ρ : ℂ) * τs‖ ≤ R / 2 := by
    intro ρ h0 h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    calc ρ * ‖τs‖ ≤ 1 * ‖τs‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ R / 2 := by linarith
  have hcont : ContinuousOn (fun ρ : ℝ => body ((ρ : ℂ) * τs)) (Set.Icc 0 1) := by
    refine hbc.comp (by fun_prop : Continuous fun ρ : ℝ => (ρ : ℂ) * τs).continuousOn (fun ρ hρ => ?_)
    exact mem_closedBall_zero_iff.mpr (by
      have := hρτ ρ hρ.1 hρ.2
      show ‖(ρ : ℂ) * τs‖ ≤ R
      linarith)
  have hg : ContinuousOn (lauG q body τs) (Set.Ioc 0 1) := by
    have hinv : ContinuousOn (fun ρ : ℝ => (((ρ : ℂ) * τs) ^ q)⁻¹) (Set.Ioc 0 1) := by
      refine ContinuousOn.inv₀ (by fun_prop) (fun ρ hρ => ?_)
      exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hρ.1.ne') hτ)
    have h2 : ContinuousOn (fun ρ : ℝ => τs * (((ρ : ℂ) * τs) ^ q)⁻¹ * body ((ρ : ℂ) * τs))
        (Set.Ioc 0 1) :=
      (continuousOn_const.mul hinv).mul (hcont.mono Set.Ioc_subset_Icc_self)
    exact h2
  have hI : ∀ ε : ℝ, 0 < ε → ε < c →
      (∫ t in t₁..(1 - ε), G t) = -∫ ρ in (((ε / c) ^ ((e : ℝ)⁻¹)))..1, lauG q body τs ρ :=
    fun ε h0 h1 => tail_cov he hc hct hg hG h0 h1
  have hrem0 : 0 ≤ 2 * Mr / R ^ K := div_nonneg (mul_nonneg (by norm_num) hMr) (pow_nonneg hR.le K)
  have hrem : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ‖lauRem K b body τs ρ‖ ≤ (2 * Mr / R ^ K) * (ρ * ‖τs‖) ^ K := by
    intro ρ h0 h1
    have h := hbrem ((ρ : ℂ) * τs) (hρτ ρ h0.le h1)
    have hn : ‖(ρ : ℂ) * τs‖ = ρ * ‖τs‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    rw [hn] at h
    unfold lauRem
    refine h.trans (le_of_eq ?_)
    ring
  obtain ⟨P, r, L, E, hfp, hL, hE⟩ := laurent_finite_part he hc hqK b hτ hrem0 hcont hrem
    (I := fun ε : ℝ => ∫ t in t₁..(1 - ε), G t) (fun ε h0 h1 => hI ε h0 h1)
  exact ⟨P, r, L, E, hfp, hL, hE⟩

/-! ## T9 -/

/-- T9: the Hadamard finite part (`Machine.Hadamard`, ramification `e`) of the truncated tail integral
`∫_{t₁}^{1-ε}` of the tracked lift exists, and the enclosure contains it. -/
theorem finitePart_chart {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS) {I F' F : FBall}
    (hI : tailEnclosure? S st f (b.toBalls S) tail zr tauS ch .phaseDerivative cert = some (I, F', F))
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioo (tail.t₀ : ℝ) 1))
    (hs : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t)) :
    ∃ (P : Polynomial ℂ) (r L : ℂ), 0 < ch.e ∧
      HasFinitePartE ch.e (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) P r L ∧
      I.Contains S L := by
  classical
  have hv : ch.valid S st f (b.toBalls S) cert tail zr tauS = true := tailEnclosure?_sound hI
  set xs := b.toBalls S with hxsdef
  have hxs : ∀ j, (xs j).Contains S (x j) := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨-, htau⟩ := htd
  obtain ⟨hZ, hY, hshape, hfin, he, τs, hτsc, hτs0, hτs⟩ := EndChart.tauStar?_sound hS hxs htau
  obtain ⟨W, hwd, -, -, -, hkraw, -, -⟩ := EndChart.valid_spec hv
  have he0 : 0 < ch.e := by omega
  have hPc : ch.curve f.poly = f.poly := by simp [EndChart.curve, hZ, hY]
  have hdiff : ch.differential f.secondDerivative = f.secondDerivative := by
    simp [EndChart.differential, hZ, hY]
  rw [hPc] at hkraw
  have hsub : 0 < 1 - (tail.t₁ : ℝ) := by linarith
  set Qb := f.poly.blowUp ch.a ch.kap ch.y0 ch.e ch.k with hQb
  set bnb := f.secondDerivative.num.blowUp ch.a ch.kap ch.y0 ch.e ch.k with hbnb
  set bdb := f.secondDerivative.den.blowUp ch.a ch.kap ch.y0 ch.e ch.k with hbdb
  have hblow : ∀ τ w : ℂ, τ ≠ 0 → τ ^ Qb.2 * Qb.1.eval x τ w =
      f.poly.eval x (cpt x ch.a + cpt x ch.kap * τ ^ ch.e) (cpt x ch.y0 + τ ^ ch.k * w) :=
    fun τ w hτ => CurvePoly.blowUp_eval_proved f.poly ch.a ch.kap ch.y0 ch.e ch.k x τ w hτ
  -- the exponents of the Laurent model
  set m0 : ℤ := (bnb.2 : ℤ) + (ch.e : ℤ) - 1 - (bdb.2 : ℤ) with hm0
  set q : ℕ := (-m0).toNat with hq
  set extra : ℕ := (m0 + q).toNat with hextra
  set K : ℕ := q + st.taylorTerms + 1 with hK
  have hqK : q ≤ K := by omega
  have hnat : bnb.2 + (ch.e - 1) + q = bdb.2 + extra :=
    nat_balance (by omega) hm0 hq hextra
  -- unfold the enclosure
  have hI' := hI
  unfold tailEnclosure? at hI'
  rw [if_pos hv, hwd, hdiff, hPc] at hI'
  simp only [Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hI'
  obtain ⟨idB, hidB, Ib, hIb, Iball, hIball, invTau, hinvTau, lg, hlg, hIeq, -, -⟩ := hI'
  -- radii
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = ((2 * (tauS.l1 + tauS.rad) + 1 : ℕ) : ℝ) / S := ⟨_, rfl⟩
  have hRpos : 0 < Rr := by
    rw [hRr]
    have h1 : (0 : ℝ) < ((2 * (tauS.l1 + tauS.rad) + 1 : ℕ) : ℝ) := by positivity
    exact div_pos h1 (by exact_mod_cast hS)
  have hball : ∀ τ : ℂ, τ ∈ Metric.closedBall (0 : ℂ) Rr ↔ (tauDisc tauS).Contains S τ := by
    intro τ
    rw [mem_closedBall_zero_iff, tauDisc_contains_iff, hRr]
  have hτsR : ‖τs‖ ≤ Rr / 2 := by rw [hRr]; exact norm_le_half_tauDisc hS hτsc
  have hτsb : τs ∈ Metric.closedBall (0 : ℂ) Rr := mem_closedBall_zero_iff.mpr (by linarith)
  -- the Krawczyk data on the disc
  let Wset : Set ℂ := {v | W.Contains S v}
  have hWc : IsCompact Wset := by
    have h : Wset = Metric.closedBall (W.cen S) ((W.rad : ℝ) / S) := by
      ext v; simp [Wset, FBall.Contains, Metric.mem_closedBall, dist_eq_norm]
    rw [h]; exact isCompact_closedBall _ _
  have hT : ∀ τ ∈ Metric.closedBall (0 : ℂ) Rr, ∃! v, v ∈ Wset ∧ Qb.1.eval x τ v = 0 := fun τ hτ =>
    (krawczykDisc_sound hS hxs ((hball τ).mp hτ) hkraw).1
  have hsimp : ∀ τ ∈ Metric.closedBall (0 : ℂ) Rr, ∀ v ∈ Wset, Qb.1.eval x τ v = 0 →
      (Qb.1.pder .y).eval x τ v ≠ 0 := fun τ hτ v hv' hq' =>
    (krawczykDisc_sound hS hxs ((hball τ).mp hτ) hkraw).2 v hv' hq'
  have hid : ∀ v ∈ Wset, idB.Contains S ((Qb.1.pder .y).eval x 0 v)⁻¹ := by
    intro v hv'
    have h1 := CurvePoly.evalBall_sound hS (Qb.1.pder .y) hxs (FBall.zero_sound S) hv'
    exact (FBall.inv?_sound hS h1 hidB).2
  obtain ⟨w, bco, hwW, hwu, hwc, hwd', hwt, -, -, hroots⟩ := chart_root_balls hS Qb.1 hxs hRpos hWc
    (Mw := ((FBall.normUp S W : ℚ) : ℝ)) (fun v hv' => FBall.norm_le_normUp hS hv') hT hsimp K
    (W0 := W) (idB := idB) (fun v hv' => hv') hid
  -- the lift is the chart branch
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
  have hvel : (l.at x).velocity = -(cpt x ch.kap * τs ^ ch.e) / (((1 - (tail.t₁ : ℝ) : ℝ)) : ℂ) := by
    have e1 : ((1 - (1 : ℝ)) / (1 - (tail.t₁ : ℝ)) : ℝ) = 0 := by simp
    have e0 : ((1 - (0 : ℝ)) / (1 - (tail.t₁ : ℝ)) : ℝ) = 1 / (1 - (tail.t₁ : ℝ)) := by simp
    have hd : (l.at x).velocity = (l.at x).point 1 - (l.at x).point 0 := by
      rw [Leg.point_eq, Leg.point_eq]; push_cast; ring
    rw [hd, hzleg 1, hzleg 0, e1, e0]
    push_cast
    ring
  have hz1 : (l.at x).point (tail.t₁ : ℝ) = cpt x ch.a + cpt x ch.kap * τs ^ ch.e := by
    rw [hτs]; ring
  have hhand := EndChart.wDisc?_spec hwd
  have hsy : s.y (tail.t₁ : ℝ) = cpt x ch.y0 + τs ^ ch.k * w τs := by
    obtain ⟨v, ⟨hvW, hvq⟩, -⟩ := hT τs hτsb
    have hvw : v = w τs := hwu τs hτsb v hvW hvq
    have hy1 : f.poly.eval x ((l.at x).point (tail.t₁ : ℝ)) (cpt x ch.y0 + τs ^ ch.k * v) = 0 := by
      have h1 := hblow τs v hτs0
      rw [hvq, mul_zero] at h1
      rw [hz1]; exact h1.symm
    have hy1disc : tail.disc.Contains S (cpt x ch.y0 + τs ^ ch.k * v) :=
      fballSubset_sound hS hhand
        (FBall.add_sound (cexprEvalBall_sound hS hxs ch.y0)
          (FBall.mul_sound hS (FBall.pow_sound hS hτsc ch.k) hvW))
    have hsT1 : tail.disc.Contains S (s.y (tail.t₁ : ℝ)) := by
      have hcl : IsClosed {y : ℂ | tail.disc.Contains S y} := by
        have h : {y : ℂ | tail.disc.Contains S y} =
            Metric.closedBall (tail.disc.cen S) ((tail.disc.rad : ℝ) / S) := by
          ext y; simp [FBall.Contains, Metric.mem_closedBall, dist_eq_norm]
        rw [h]; exact Metric.isClosed_closedBall
      have hcw : ContinuousAt s.y (tail.t₁ : ℝ) := hsc.continuousAt (Ioo_mem_nhds ht01 ht1)
      have hcw' : Filter.Tendsto s.y (nhdsWithin (tail.t₁ : ℝ) (Set.Iio (tail.t₁ : ℝ)))
          (nhds (s.y tail.t₁)) :=
        hcw.tendsto.mono_left nhdsWithin_le_nhds
      refine hcl.mem_of_tendsto hcw' ?_
      filter_upwards [Ioo_mem_nhdsLT ht01] with t ht using hdisc t ht
    have huniq := (krawczykDisc_sound hS hxs
      (LegSpec.pieceBall_sound hS l hxs tail.t₀ tail.t₁ (t := (tail.t₁ : ℝ)) ⟨ht01.le, le_rfl⟩) htube).1
    have h2 : s.y (tail.t₁ : ℝ) = cpt x ch.y0 + τs ^ ch.k * v :=
      huniq.unique ⟨hsT1, (hs _ ⟨ht01, ht1⟩).1⟩ ⟨hy1disc, hy1⟩
    rw [h2, hvw]
  have hlift := tail_lift_eq f.poly Qb.1 x Qb.2 ch.e ch.k (by omega) (cpt x ch.a) (cpt x ch.kap)
    (cpt x ch.y0) hblow hwc (fun τ hτ => (hwW τ hτ).2) hτs0 (by linarith) (l.at x).continuous_point ht1
    hzleg ht01 hsc (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2) hsy
  -- ball facts
  have hbd0 : ∀ τ ∈ Metric.closedBall (0 : ℂ) Rr, bdb.1.eval x τ (w τ) ≠ 0 := by
    intro τ hτ
    have hb1 := CurvePoly.evalBall_sound hS bdb.1 hxs ((hball τ).mp hτ) (hwW τ hτ).1
    exact (FBall.inv?_sound hS hb1 hIball).1
  set pp : Polynomial ℂ := Polynomial.C ((ch.e : ℂ) * cpt x ch.kap) * Polynomial.X ^ extra with hpp
  have hpev : ∀ τ : ℂ, pp.eval τ = τ ^ extra * ((ch.e : ℂ) * cpt x ch.kap) := by
    intro τ
    simp only [hpp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  set body : ℂ → ℂ := fun τ => pp.eval τ * (bnb.1.eval x τ (w τ) / bdb.1.eval x τ (w τ)) with hbodydef
  obtain ⟨hbc, hbd, hbt, hδ0⟩ := body_analytic x bnb.1 bdb.1 pp hRpos hwc hwd' hwt hbd0
  set bt : ℕ → ℂ := fun j => PowerSeries.coeff j
    ((pp : PowerSeries ℂ) * (chartSer bnb.1 x bco * (chartSer bdb.1 x bco)⁻¹)) with hbtdef
  -- the bound on the circle
  set Rq : ℚ := FBall.normUp S (tauDisc tauS) with hRq
  set Mq : ℚ := Rq ^ extra * ch.e * FBall.normUp S (ch.kap.evalBall S xs) *
    FBall.normUp S (bnb.1.evalBall S xs (tauDisc tauS) W) * FBall.normUp S Iball with hMq
  have hRqR : ((Rq : ℚ) : ℝ) = Rr := by
    rw [hRr]
    have h1 : ((tauDisc tauS).l1 + (tauDisc tauS).rad : ℕ) = 2 * (tauS.l1 + tauS.rad) + 1 := by
      simp [tauDisc, FBall.l1]
    simp only [hRq, FBall.normUp]
    rw [h1]
    push_cast
    first | done | ring
  have hnu : ∀ bb : FBall, 0 ≤ FBall.normUp S bb := fun bb => by unfold FBall.normUp; positivity
  have hRq0 : 0 ≤ Rq := hnu _
  have hMq0' : 0 ≤ Mq := by
    rw [hMq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hRq0 _) (Nat.cast_nonneg _))
      (hnu _)) (hnu _)) (hnu _)
  have hMq0 : (0 : ℝ) ≤ (Mq : ℝ) := Rat.cast_nonneg.mpr hMq0'
  have hMbound : ∀ τ : ℂ, ‖τ‖ = Rr → ‖body τ‖ ≤ (Mq : ℝ) := by
    intro τ hτ
    have hτb : τ ∈ Metric.closedBall (0 : ℂ) Rr := mem_closedBall_zero_iff.mpr hτ.le
    have hτd := (hball τ).mp hτb
    have hwτ := (hwW τ hτb).1
    have hN := FBall.norm_le_normUp hS (CurvePoly.evalBall_sound hS bnb.1 hxs hτd hwτ)
    have hIn := FBall.norm_le_normUp hS
      (FBall.inv?_sound hS (CurvePoly.evalBall_sound hS bdb.1 hxs hτd hwτ) hIball).2
    have hκ := FBall.norm_le_normUp hS (cexprEvalBall_sound hS hxs ch.kap)
    have hMqR : ((Mq : ℚ) : ℝ) = Rr ^ extra * (((ch.e : ℕ) : ℝ) * ((FBall.normUp S (ch.kap.evalBall S xs) : ℚ) : ℝ)) *
        ((((FBall.normUp S (bnb.1.evalBall S xs (tauDisc tauS) W) : ℚ) : ℝ)) *
          ((FBall.normUp S Iball : ℚ) : ℝ)) := by
      rw [hMq]
      push_cast
      rw [← hRqR]
      ring
    have hbτ : body τ = τ ^ extra * ((ch.e : ℂ) * cpt x ch.kap) *
        (bnb.1.eval x τ (w τ) * (bdb.1.eval x τ (w τ))⁻¹) := by
      show pp.eval τ * (bnb.1.eval x τ (w τ) / bdb.1.eval x τ (w τ)) = _
      rw [hpev, div_eq_mul_inv]
    rw [hMqR, hbτ, norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_natCast, hτ]
    have hpw : 0 ≤ Rr ^ extra := pow_nonneg hRpos.le _
    have hnk : 0 ≤ ((FBall.normUp S (ch.kap.evalBall S xs) : ℚ) : ℝ) := Rat.cast_nonneg.mpr (hnu _)
    have hnN : 0 ≤ ((FBall.normUp S (bnb.1.evalBall S xs (tauDisc tauS) W) : ℚ) : ℝ) :=
      Rat.cast_nonneg.mpr (hnu _)
    have hnI : 0 ≤ ((FBall.normUp S Iball : ℚ) : ℝ) := Rat.cast_nonneg.mpr (hnu _)
    have hce : (0 : ℝ) ≤ ((ch.e : ℕ) : ℝ) := Nat.cast_nonneg _
    refine mul_le_mul (mul_le_mul le_rfl (mul_le_mul le_rfl hκ (norm_nonneg _) hce)
      (mul_nonneg hce (norm_nonneg _)) hpw) (mul_le_mul hN hIn (norm_nonneg _) hnN)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hpw (mul_nonneg hce hnk))
  obtain ⟨b', hb't, -, hb'rem⟩ := Eval.cauchy_taylor hRpos hMq0 hbc hbd hMbound
  have hbb : b' = bt := Eval.IsTaylor.unique hb't hbt
  -- the series on balls
  set Y := BSeries.padTo K (BSeries.rootStep S (coefSeries S Qb.1 xs K) Qb.1.deg K W idB K) with hYdef
  have hYlen : Y.len = K := BSeries.padTo_len (by simp [BSeries.length_rootStep])
  have hYc : Y.Contains S (fun j => PowerSeries.coeff j (PowerSeries.mk bco)) := by
    refine BSeries.padTo_contains (by simp [BSeries.length_rootStep]) ?_
    intro j hj
    rw [PowerSeries.coeff_mk]
    exact hroots j hj
  have hlq : ∀ (P : CurvePoly n) (k : ℕ), Y.len ≤ (coefSeries S P xs K k).len := by
    intro P k; rw [hYlen]; simp [coefSeries, BSeries.len]
  set Nb := BSeries.evalBS S (coefSeries S bnb.1 xs K) bnb.1.deg Y with hNbdef
  set Db := BSeries.evalBS S (coefSeries S bdb.1 xs K) bdb.1.deg Y with hDbdef
  have hIb' : BSeries.inv? S Db = some Ib := hIb
  have hNb : Nb.Contains S (fun j => PowerSeries.coeff j (chartSer bnb.1 x bco)) :=
    BSeries.evalBS_sound hS (fun k => ((CFP.toPolynomial (bnb.1.coeffAt k) x : Polynomial ℂ) : PowerSeries ℂ))
      (coefSeries S bnb.1 xs K) bnb.1.deg (fun k => coefSeries_sound hS bnb.1 hxs K k) hYc
      (fun k => hlq bnb.1 k)
  have hDb : Db.Contains S (fun j => PowerSeries.coeff j (chartSer bdb.1 x bco)) :=
    BSeries.evalBS_sound hS (fun k => ((CFP.toPolynomial (bdb.1.coeffAt k) x : Polynomial ℂ) : PowerSeries ℂ))
      (coefSeries S bdb.1 xs K) bdb.1.deg (fun k => coefSeries_sound hS bdb.1 hxs K k) hYc
      (fun k => hlq bdb.1 k)
  have hinv : ∀ k, BSeries.seqMul (fun j => PowerSeries.coeff j (chartSer bdb.1 x bco))
      (fun j => PowerSeries.coeff j (chartSer bdb.1 x bco)⁻¹) k = if k = 0 then 1 else 0 := by
    intro k
    rw [← BSeries.coeff_mul_eq, PowerSeries.mul_inv_cancel _ hδ0, PowerSeries.coeff_one]
  have hIbc : Ib.Contains S (fun j => PowerSeries.coeff j (chartSer bdb.1 x bco)⁻¹) :=
    (BSeries.inv?_sound hS hDb hinv hIb').2
  have hMul : (BSeries.mul S Nb Ib).Contains S
      (fun j => PowerSeries.coeff j (chartSer bnb.1 x bco * (chartSer bdb.1 x bco)⁻¹)) :=
    (BSeries.mul_sound hS hNb hIbc).congr (fun j => (BSeries.coeff_mul_eq _ _ j).symm)
  have hShift := BSeries.shift_sound hMul extra
  have hkb : (FBall.mulInt (ch.e : Int) (ch.kap.evalBall S xs)).Contains S
      (((ch.e : Int) : ℂ) * cpt x ch.kap) :=
    FBall.mulInt_sound (ch.e : Int) (cexprEvalBall_sound hS hxs ch.kap)
  have hBbc : (BSeries.scale S (FBall.mulInt (ch.e : Int) (ch.kap.evalBall S xs))
      (BSeries.shift extra (BSeries.mul S Nb Ib))).Contains S bt := by
    refine (BSeries.scale_sound hS hkb hShift).congr (fun j => ?_)
    rw [hbtdef]
    simp only [hpp]
    rw [coeff_shift_scale]
    simp
  have hNblen : Nb.len = K := by
    rw [hNbdef, BSeries.evalBS_len S _ _ Y (fun k => hlq bnb.1 k), hYlen]
  have hDblen : Db.len = K := by
    rw [hDbdef, BSeries.evalBS_len S _ _ Y (fun k => hlq bdb.1 k), hYlen]
  have hIblen : Ib.len = K := by rw [BSeries.inv?_len hIb', hDblen]
  have hlenB : K ≤ (BSeries.scale S (FBall.mulInt (ch.e : Int) (ch.kap.evalBall S xs))
      (BSeries.shift extra (BSeries.mul S Nb Ib))).len := by
    rw [BSeries.len_scale, BSeries.len_shift, BSeries.len_mul, hNblen, hIblen]
    omega
  -- the pointwise integrand identity
  have hGid : ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1,
      f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity =
      (tailRhoD ch.e (1 - (tail.t₁ : ℝ)) t : ℂ) *
        lauG q body τs (tailRho ch.e (1 - (tail.t₁ : ℝ)) t) := by
    intro t ht
    have hρmem := tailRho_mem he0 hsub rfl ht.1 ht.2
    have hρ0 := hρmem.1
    have hτ' : (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hρ0.ne') hτs0
    have hρe : (tailRho ch.e (1 - (tail.t₁ : ℝ)) t) ^ ch.e = (1 - t) / (1 - (tail.t₁ : ℝ)) :=
      Real.rpow_inv_natCast_pow (div_nonneg (by linarith [ht.2]) hsub.le) (by omega)
    have hz' : (l.at x).point t = cpt x ch.a +
        cpt x ch.kap * (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ^ ch.e := by
      rw [hzleg t, mul_pow, ← Complex.ofReal_pow, hρe]; ring
    have hy' := hlift t ht
    have hτball : (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ∈
        Metric.closedBall (0 : ℂ) Rr := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
      calc tailRho ch.e (1 - (tail.t₁ : ℝ)) t * ‖τs‖ ≤ 1 * ‖τs‖ :=
            mul_le_mul_of_nonneg_right hρmem.2 (norm_nonneg _)
        _ ≤ Rr := by linarith
    have hD0 := hbd0 _ hτball
    have hnumV : f.secondDerivative.num.eval x ((l.at x).point t) (s.y t) =
        (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ^ bnb.2 *
          bnb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)
            (w (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)) := by
      rw [hz', hy']
      exact (CurvePoly.blowUp_eval_proved f.secondDerivative.num ch.a ch.kap ch.y0 ch.e ch.k x _ _ hτ').symm
    have hdenV : f.secondDerivative.den.eval x ((l.at x).point t) (s.y t) =
        (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ^ bdb.2 *
          bdb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)
            (w (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)) := by
      rw [hz', hy']
      exact (CurvePoly.blowUp_eval_proved f.secondDerivative.den ch.a ch.kap ch.y0 ch.e ch.k x _ _ hτ').symm
    have hbodyρ : body (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) =
        (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs) ^ extra * ((ch.e : ℂ) * cpt x ch.kap) *
          (bnb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)
              (w (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)) /
            bdb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs)
              (w (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs))) := by
      show pp.eval _ * (_ / _) = _
      rw [hpev]
    unfold CurveFun.value
    exact tail_integrand (by omega) hnat hsub ht.2 hτs0 hD0 hnumV hdenV hvel hbodyρ
  -- the finite part
  have hbrem : ∀ τ : ℂ, ‖τ‖ ≤ Rr / 2 →
      ‖body τ - ∑ i ∈ Finset.range K, bt i * τ ^ i‖ ≤ 2 * (Mq : ℝ) * (‖τ‖ / Rr) ^ K := by
    intro τ hτ
    have h1 := hb'rem τ hτ K
    rw [hbb] at h1
    exact h1
  obtain ⟨P, r, L, E, hfp, hL, hE⟩ := tail_fp_abstract he0 hsub rfl hqK bt hτs0 hRpos hMq0 hτsR hbc hbrem
    (G := fun t => f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) hGid
  refine ⟨P, r, L, he0, hfp, ?_⟩
  -- the ball formula
  have hlgC : lg.Contains S (Real.log (1 - (tail.t₁ : ℝ)) : ℂ) := by
    have hz1' : ((((1 - tail.t₁ : ℚ).num : ℤ) : ℂ) / (((1 - tail.t₁ : ℚ).den : ℕ) : ℂ)) =
        (((1 - (tail.t₁ : ℝ) : ℝ)) : ℂ) := by
      rw [← Rat.cast_def]
      push_cast
      first | done | ring
    have hc1 := FBall.ofFrac_sound hS (1 - tail.t₁ : ℚ).num (Nat.pos_of_ne_zero (1 - tail.t₁ : ℚ).den_nz)
    rw [hz1'] at hc1
    obtain ⟨-, hlgc⟩ := FBall.log?_sound hS hc1 hlg
    rwa [← Complex.ofReal_log hsub.le] at hlgc
  have hinvC : invTau.Contains S τs⁻¹ := (FBall.inv?_sound hS hτsc hinvTau).2
  have hE' : ‖E‖ ≤ ((tailErrRad S q K Mq Rq (FBall.normUp S tauS) : ℕ) : ℝ) / S := by
    refine hE.trans ?_
    have hrem : (2 * (Mq : ℝ) / Rr ^ K) ≤ ((2 * Mq / Rq ^ K : ℚ) : ℝ) :=
      le_of_eq (by push_cast; rw [hRqR])
    exact tailErrRad_sound hS q K Mq Rq (FBall.normUp S tauS)
      (div_nonneg (mul_nonneg (by norm_num) hMq0) (pow_nonneg hRpos.le K)) (norm_nonneg _) hrem
      (FBall.norm_le_normUp hS hτsc)
  have hsound := tailFPBall_sound hS he0 hqK hlenB hBbc hτsc hinvC hlgC hE'
  rw [← hIeq, hL]
  exact hsound

#print axioms finitePart_chart

end CatalanCore.Uniform.Decay.Machine
