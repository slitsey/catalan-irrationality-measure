module

public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndLeadCoeff

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 end derivative, `dF / F`: the generic argument shared by the chord end and the end at infinity

* `phase_joint_cont`: the pulled-back phase is jointly continuous in `(x, ρ)` on `B × [ρ₀, 1]`;
* `norm_ge_of_rate`, `tendsto_of_rate`: facts about a family converging at a uniform rate;
* `fp_log_identity`: the finite parts of `∫ d/φ` for two parameters differ by the logarithmic variation of the
  ratio `φ / φ₀` between the start and the end of the tail;
* `leadF_differentiableWithinAt`: the leading coefficient is differentiable in the parameter. -/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology MeasureTheory intervalIntegral Finset Complex Polynomial
open CatalanCore.Uniform.Decay.Machine.Eval

section gen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pulled-back phase `Ψ x ρ` is jointly continuous in `(x, ρ)` on `B × [ρ₀, 1]`, given the integral
representations of `V = F'` and of `Ψ = F` along the chart radius (with `zA' = w s ρ^{s-1}`). -/
theorem phase_joint_cont (F : CircleFam E) {q : ℕ} {s : ℤ} {B : Set E} (hFC : F.C = B)
    (V Ψ : E → ℝ → ℂ) (V1 Ψ1 w : E → ℂ)
    (hV1 : ContinuousOn V1 B) (hΨ1 : ContinuousOn Ψ1 B) (hw : ContinuousOn w B)
    (hVrep : ∀ x ∈ B, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, V x ρ = V1 x - ∫ r in ρ..1, lauG q (F.body x) (F.τs x) r)
    (hΨrep : ∀ x ∈ B, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
      Ψ x ρ = Ψ1 x - ∫ r in ρ..1, V x r * (w x * (s : ℂ) * (r : ℂ) ^ (s - 1)))
    {ρ0 : ℝ} (hρ0 : 0 < ρ0) :
    ContinuousOn (fun p : E × ℝ => Ψ p.1 p.2) (B ×ˢ Set.Icc ρ0 1) := by
  have hBc : IsCompact B := hFC ▸ F.hC
  have hsub : B ×ˢ Set.Icc ρ0 1 ⊆ F.C ×ˢ Set.Ioc (0 : ℝ) 1 := fun p hp =>
    ⟨hFC ▸ hp.1, lt_of_lt_of_le hρ0 hp.2.1, hp.2.2⟩
  have hg : ContinuousOn (fun p : E × ℝ => lauG q (F.body p.1) (F.τs p.1) p.2) (B ×ˢ Set.Icc ρ0 1) :=
    (F.lauG_joint q).mono hsub
  have hint1 := cont_primitive hBc hρ0 (H := fun x r => lauG q (F.body x) (F.τs x) r) hg
  have hVh : ContinuousOn (fun p : E × ℝ => V1 p.1 - ∫ r in p.2..1, lauG q (F.body p.1) (F.τs p.1) r)
      (B ×ˢ Set.Icc ρ0 1) :=
    (hV1.comp continuousOn_fst (fun p (hp : p ∈ B ×ˢ Set.Icc ρ0 1) => hp.1)).sub hint1
  have hz : ContinuousOn (fun p : E × ℝ => w p.1 * (s : ℂ) * ((p.2 : ℝ) : ℂ) ^ (s - 1)) (B ×ˢ Set.Icc ρ0 1) := by
    refine ((hw.comp continuousOn_fst (fun p (hp : p ∈ B ×ˢ Set.Icc ρ0 1) => hp.1)).mul continuousOn_const).mul ?_
    have hcoe : ContinuousOn (fun p : E × ℝ => ((p.2 : ℝ) : ℂ)) (B ×ˢ Set.Icc ρ0 1) :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn
    refine hcoe.zpow₀ _ (fun p (hp : p ∈ B ×ˢ Set.Icc ρ0 1) => Or.inl ?_)
    show ((p.2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (lt_of_lt_of_le hρ0 hp.2.1).ne'
  have hH : ContinuousOn (fun p : E × ℝ => (V1 p.1 - ∫ r in p.2..1, lauG q (F.body p.1) (F.τs p.1) r) *
      (w p.1 * (s : ℂ) * ((p.2 : ℝ) : ℂ) ^ (s - 1))) (B ×ˢ Set.Icc ρ0 1) := hVh.mul hz
  have hint2 := cont_primitive hBc hρ0
    (H := fun x r => (V1 x - ∫ r' in r..1, lauG q (F.body x) (F.τs x) r') * (w x * (s : ℂ) * ((r : ℝ) : ℂ) ^ (s - 1)))
    hH
  have hPh : ContinuousOn (fun p : E × ℝ => Ψ1 p.1 - ∫ r in p.2..1,
      (V1 p.1 - ∫ r' in r..1, lauG q (F.body p.1) (F.τs p.1) r') * (w p.1 * (s : ℂ) * ((r : ℝ) : ℂ) ^ (s - 1)))
      (B ×ˢ Set.Icc ρ0 1) := (hΨ1.comp continuousOn_fst (fun p (hp : p ∈ B ×ˢ Set.Icc ρ0 1) => hp.1)).sub hint2
  refine hPh.congr (fun p hp => ?_)
  obtain ⟨hxB, hρ1, hρ2⟩ := hp
  have hρ : p.2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hρ0 hρ1, hρ2⟩
  rw [hΨrep p.1 hxB p.2 hρ]
  congr 1
  refine intervalIntegral.integral_congr (fun r hr => ?_)
  rw [Set.uIcc_of_le hρ2] at hr
  have hr' : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hρ.1 hr.1, hr.2⟩
  rw [hVrep p.1 hxB r hr']

end gen

/-! ### Rates -/

theorem norm_ge_of_rate {u : ℝ → ℂ} {a : ℂ} {m K : ℝ} (hK : 0 ≤ K)
    (hlow : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, m ≤ ‖u ρ‖) (hrate : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖u ρ - a‖ ≤ K * ρ) :
    m ≤ ‖a‖ := by
  by_contra h
  have h := not_le.1 h
  set ρ : ℝ := min 1 ((m - ‖a‖) / (2 * (K + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (by have : 0 < m - ‖a‖ := by linarith
                                         positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ2 : ρ ≤ (m - ‖a‖) / (2 * (K + 1)) := min_le_right _ _
  have h1 := hlow ρ ⟨hρ0, hρ1⟩
  have h2 := hrate ρ ⟨hρ0, hρ1⟩
  have h3 : ‖u ρ‖ ≤ ‖a‖ + ‖u ρ - a‖ := by
    calc ‖u ρ‖ = ‖a + (u ρ - a)‖ := by ring_nf
      _ ≤ ‖a‖ + ‖u ρ - a‖ := norm_add_le _ _
  have h4 : K * ρ ≤ (m - ‖a‖) / 2 := by
    calc K * ρ ≤ K * ((m - ‖a‖) / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hρ2 hK
      _ = (m - ‖a‖) / 2 * (K / (K + 1)) := by field_simp
      _ ≤ (m - ‖a‖) / 2 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [div_le_one (by linarith)]; linarith
      _ = (m - ‖a‖) / 2 := by ring
  linarith

theorem tendsto_of_rate {u : ℝ → ℂ} {a : ℂ} {K : ℝ} (hrate : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖u ρ - a‖ ≤ K * ρ) :
    Tendsto u (𝓝[>] 0) (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hKρ : Tendsto (fun ρ : ℝ => K * ρ) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ρ : ℝ => K * ρ) (𝓝 0) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id : Continuous fun ρ : ℝ => K * ρ).tendsto 0
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall fun ρ => norm_nonneg _) ?_ hKρ
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ρ hρ using hrate ρ ⟨hρ.1, hρ.2.le⟩

/-! ### The finite parts of two parameters differ by the logarithmic variation of the ratio -/

theorem fp_log_identity {e : ℕ} (he : 0 < e) {t1 : ℝ} {cut : ℝ → ℝ} {J Jo : Set ℝ}
    (hJ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), t1 ≤ cut ε ∧ Set.Icc t1 (cut ε) ⊆ J ∧ Set.Ioo t1 (cut ε) ⊆ Jo)
    (ht1 : t1 ∈ J) {φ φ0 d d0 : ℝ → ℂ}
    (hφc : ContinuousOn φ J) (hφ0c : ContinuousOn φ0 J) (hdc : ContinuousOn d J) (hd0c : ContinuousOn d0 J)
    (hφd : ∀ t ∈ Jo, HasDerivAt φ (d t) t) (hφ0d : ∀ t ∈ Jo, HasDerivAt φ0 (d0 t) t)
    (hne : ∀ t ∈ J, φ t ≠ 0) (hne0 : ∀ t ∈ J, φ0 t ≠ 0) (hslit : ∀ t ∈ J, φ t / φ0 t ∈ Complex.slitPlane)
    {R : ℂ} (hR : R ∈ Complex.slitPlane)
    (hlim : Tendsto (fun ε => φ (cut ε) / φ0 (cut ε)) (𝓝[>] 0) (𝓝 R))
    {P P0 : ℂ[X]} {r r0 L L0 : ℂ}
    (h : HasFinitePartE e (fun ε => ∫ t in t1..cut ε, d t / φ t) P r L)
    (h0 : HasFinitePartE e (fun ε => ∫ t in t1..cut ε, d0 t / φ0 t) P0 r0 L0) :
    finitePart (fun ε => ∫ t in t1..cut ε, d t / φ t) =
      finitePart (fun ε => ∫ t in t1..cut ε, d0 t / φ0 t) +
        (Complex.log R - Complex.log (φ t1 / φ0 t1)) := by
  have hq : ∀ ε : ℝ, ε ∈ {ε : ℝ | t1 ≤ cut ε ∧ Set.Icc t1 (cut ε) ⊆ J ∧ Set.Ioo t1 (cut ε) ⊆ Jo} →
      (∫ t in t1..cut ε, d t / φ t) - (∫ t in t1..cut ε, d0 t / φ0 t) =
        Complex.log (φ (cut ε) / φ0 (cut ε)) - Complex.log (φ t1 / φ0 t1) := by
    intro ε ⟨h1, h2, h3⟩
    have hIcc : ∀ {g : ℝ → ℂ}, ContinuousOn g J → ContinuousOn g (Set.Icc t1 (cut ε)) := fun hg => hg.mono h2
    have hi1 : IntervalIntegrable (fun t => d t / φ t) volume t1 (cut ε) :=
      ((hIcc hdc).div (hIcc hφc) (fun t ht => hne t (h2 ht))).intervalIntegrable_of_Icc h1
    have hi2 : IntervalIntegrable (fun t => d0 t / φ0 t) volume t1 (cut ε) :=
      ((hIcc hd0c).div (hIcc hφ0c) (fun t ht => hne0 t (h2 ht))).intervalIntegrable_of_Icc h1
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact log_ratio_integral h1 (hIcc hφc) (hIcc hφ0c) (fun t ht => hφd t (h3 ht)) (fun t ht => hφ0d t (h3 ht))
      (fun t ht => hne t (h2 ht)) (fun t ht => hne0 t (h2 ht)) (fun t ht => hslit t (h2 ht)) (hi1.sub hi2)
  have hlimlog : Tendsto (fun ε => Complex.log (φ (cut ε) / φ0 (cut ε)) - Complex.log (φ t1 / φ0 t1))
      (𝓝[>] 0) (𝓝 (Complex.log R - Complex.log (φ t1 / φ0 t1))) :=
    (((continuousAt_clog hR).tendsto.comp hlim)).sub_const _
  refine finitePart_sub_of_tendsto he h h0 (hlimlog.congr' ?_)
  filter_upwards [hJ] with ε hε
  exact (hq ε hε).symm

/-! ### The leading coefficient is differentiable in the parameter -/

section lead

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem leadF_differentiableWithinAt (F G : CircleFam E) (q e : ℕ) {B : Set E} (hFC : F.C = B) (hGC : G.C = B)
    {x₀ : E} (hx₀ : x₀ ∈ B) {S w v₁ Ψ₁ : E → ℂ}
    (hS : DifferentiableWithinAt ℝ S B x₀) (hw : DifferentiableWithinAt ℝ w B x₀)
    (hv : DifferentiableWithinAt ℝ v₁ B x₀) (hΨ : DifferentiableWithinAt ℝ Ψ₁ B x₀) (p : ℕ) (c : ℝ) :
    DifferentiableWithinAt ℝ (fun x => leadF F G q e x (S x) (w x) (v₁ x) (Ψ₁ x) p c) B x₀ := by
  have hF0 : x₀ ∈ F.C := hFC ▸ hx₀
  have hG0 : x₀ ∈ G.C := hGC ▸ hx₀
  have hdC : ∀ (N : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumC F q N y m) B x₀ := fun N m => by
    have := cumC_differentiableWithinAt F q N hF0 m
    rwa [hFC] at this
  have hdCG : ∀ (N : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumC G q N y m) B x₀ := fun N m => by
    have := cumC_differentiableWithinAt G q N hG0 m
    rwa [hGC] at this
  have hdD : ∀ (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumD F q y m) B x₀ := fun m => by
    have := cumD_differentiableWithinAt F q hF0 m
    rwa [hFC] at this
  have hdDG : ∀ (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumD G q y m) B x₀ := fun m => by
    have := cumD_differentiableWithinAt G q hG0 m
    rwa [hGC] at this
  unfold leadF
  refine DifferentiableWithinAt.sub ?_ ?_
  · refine DifferentiableWithinAt.add (differentiableWithinAt_single hΨ _ _) ?_
    refine DifferentiableWithinAt.mul (differentiableWithinAt_const _) ?_
    refine DifferentiableWithinAt.add (DifferentiableWithinAt.add (DifferentiableWithinAt.add
      (differentiableWithinAt_single (hw.mul hv) _ _) (differentiableWithinAt_single (hv.mul hw).neg _ _))
      (hw.mul (hdC _ _))) ((hw.mul hS).neg.mul (hdCG _ _))
  · refine DifferentiableWithinAt.mul ?_ (differentiableWithinAt_const _)
    have hd : DifferentiableWithinAt ℝ (fun y => (-1 : ℂ) * (w y * cumD F q y (0 - (p : ℤ) - (e : ℤ)) +
        (-(w y * S y)) * cumD G q y (0 - (p : ℤ)))) B x₀ :=
      DifferentiableWithinAt.mul (differentiableWithinAt_const (-1 : ℂ))
        ((hw.mul (hdD (0 - (p : ℤ) - (e : ℤ)))).add ((hw.mul hS).neg.mul (hdDG (0 - (p : ℤ)))))
    exact dwa_div_const hd (e : ℂ)

end lead

end CatalanCore.Uniform.Decay.Machine
