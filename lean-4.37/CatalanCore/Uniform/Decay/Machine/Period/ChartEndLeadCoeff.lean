module

public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndRows
public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndLogCore

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 end derivative, `dF / F` at a chord end: the leading coefficient of the phase

The phase `Φ(t)`, in the chart radius, is `Φ(tOf ρ) = Φ(t₁) - J(ρ)`, with `J(δ) = ∫_δ^1 v zA'` expanded by
`row0_exp_gen` (all coefficients, not only the constant term). If `ρ^p Φ(tOf ρ) → a` at the rate `K ρ`, then `a`
is the explicit coefficient `leadF`, a differentiable function of the parameter. -/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology MeasureTheory intervalIntegral Finset Complex
open CatalanCore.Uniform.Decay.Machine.Eval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `F' dz` row at an end, with every coefficient of the expansion (not only `c 0`, `c (-s)`). -/
theorem row0_exp_gen (F G : CircleFam E) {x : E} (hx : x ∈ F.C) (hxG : x ∈ G.C) (q q' : ℕ) {s : ℤ}
    (hs : s ≠ 0) (S w v₁ : ℂ) (R : ℕ) {v : ℝ → ℂ} (hvc : ContinuousOn v (Set.Ioc 0 1))
    (hv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (lauG q (F.body x) (F.τs x) ρ) ρ) (hv1 : v 1 = v₁)
    (hM : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ s =
      S * lauG q' (G.body x) (G.τs x) ρ) :
    ∃ c d : ℤ → ℂ, Exp (fun δ => ∫ ρ in δ..1, v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1))) c d ((R : ℤ) + 1) ∧
      (∀ m, c m = (Pi.single (0 : ℤ) (w * v₁) : ℤ → ℂ) m + (Pi.single s (-(v₁ * w)) : ℤ → ℂ) m +
        w * cumC F q ((-s).toNat + R) x (m - s) + (-(w * S)) * cumC G q' R x m) ∧
      (∀ m, d m = w * cumD F q x (m - s) + (-(w * S)) * cumD G q' x m) := by
  classical
  set N : ℕ := (-s).toNat + R with hN
  have hNs : (R : ℤ) + 1 ≤ (N : ℤ) + 1 + s := by omega
  have hgc : ContinuousOn (lauG q (F.body x) (F.τs x)) (Set.Ioc 0 1) :=
    (F.lauG_cont q hx).mono (fun ρ hρ => hρ)
  have hρc : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ≠ 0 := fun ρ hρ => by exact_mod_cast hρ.1.ne'
  have hUc : ContinuousOn (fun ρ : ℝ => w * (ρ : ℂ) ^ s) (Set.Ioc 0 1) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ s fun ρ hρ => Or.inl (hρc ρ hρ))
  have hUpc : ContinuousOn (fun ρ : ℝ => w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) (Set.Ioc 0 1) :=
    (continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ (s - 1) fun ρ hρ =>
      Or.inl (hρc ρ hρ)))
  have hU : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ : ℝ => w * (ρ : ℂ) ^ s)
      (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) ρ := by
    intro ρ hρ
    have h := ((hasDerivAt_zpow s (ρ : ℂ) (Or.inl (hρc ρ ⟨hρ.1, hρ.2.le⟩))).comp_ofReal).const_mul w
    convert h using 1
    ring
  have hfun : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫ ρ in δ..1, v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) =
        (w * v₁) * (δ : ℂ) ^ (0 : ℤ) + (-(v₁ * w)) * (δ : ℂ) ^ s +
          w * ((δ : ℂ) ^ s * ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ) +
          (-(w * S)) * ∫ ρ in δ..1, lauG q' (G.body x) (G.τs x) ρ := by
    intro δ hδ hδ1
    have hsub : Set.Icc δ 1 ⊆ Set.Ioc 0 1 := fun ρ hρ => ⟨lt_of_lt_of_le hδ hρ.1, hρ.2⟩
    have h1 := row_ident hδ hδ1 hvc hv hgc hUc hU hUpc
    rw [h1, hv1]
    have hM' : ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ * (w * (ρ : ℂ) ^ s) =
        w * (S * ∫ ρ in δ..1, lauG q' (G.body x) (G.τs x) ρ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
      rw [Set.uIcc_of_le hδ1] at hρ
      have := hM ρ (hsub hρ)
      linear_combination w * this
    rw [hM']
    simp only [Complex.ofReal_one, one_zpow, zpow_zero]
    ring
  have E1 := exp_monomial (0 : ℤ) (w * v₁) ((R : ℤ) + 1)
  have E2 := exp_monomial s (-(v₁ * w)) ((R : ℤ) + 1)
  have E3 := exp_smul (exp_mul_zpow (cum_exp F q N hx) s) w
  have E4 := exp_smul (cum_exp G q' R hxG) (-(w * S))
  have hsum := exp_add (exp_add (exp_add E1 E2) E3) E4
  have hr : (R : ℤ) + 1 ≤ min (min (min ((R : ℤ) + 1) ((R : ℤ) + 1)) ((N : ℤ) + 1 + s)) (((R : ℕ) : ℤ) + 1) := by
    exact le_min (le_min (le_min le_rfl le_rfl) hNs) le_rfl
  have hE := exp_mono hsum hr
  refine ⟨_, _, exp_congr (fun δ hδ hδ1 => (hfun δ hδ hδ1).symm) (fun m => rfl) (fun m => rfl) hE,
    fun m => rfl, fun m => ?_⟩
  simp

/-- The tail radius tends to `0` from the right. -/
theorem tendsto_tail_radius {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ => (ε / c) ^ ((e : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have he' : (0 : ℝ) < (e : ℝ)⁻¹ := by positivity
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun ε : ℝ => ε / c) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_id.div_const c).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    have h2 := (Real.continuousAt_rpow_const (0 : ℝ) ((e : ℝ)⁻¹) (Or.inr he'.le)).tendsto.comp h1
    rw [Real.zero_rpow he'.ne'] at h2
    exact h2
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Real.rpow_pos_of_pos (div_pos hε hc) _

/-- If `ψ` has an expansion and `ψ ρ → a` at the rate `K ρ`, then `a` is the constant term of the finite part. -/
theorem lead_coeff_eq {ψ : ℝ → ℂ} {c' d' : ℤ → ℂ} {r : ℤ} (h : Exp ψ c' d' r) (hr : 1 ≤ r) {e : ℕ} (he : 0 < e)
    {c : ℝ} (hc : 0 < c) {a : ℂ} {K : ℝ} (hrate : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖ψ ρ - a‖ ≤ K * ρ) :
    a = c' 0 - (d' 0 / e) * (Real.log c : ℂ) := by
  obtain ⟨Q, hQ⟩ := exp_hasFinitePartLogE h hr he hc (I := fun ε => ψ ((ε / c) ^ ((e : ℝ)⁻¹)))
    (fun ε _ _ => rfl)
  have hψ : Tendsto ψ (𝓝[>] 0) (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hKρ : Tendsto (fun ρ : ℝ => K * ρ) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ρ : ℝ => K * ρ) (𝓝 0) (𝓝 (K * 0)) :=
        (continuous_const.mul continuous_id : Continuous fun ρ : ℝ => K * ρ).tendsto 0
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Filter.Eventually.of_forall fun ρ => norm_nonneg _) ?_ hKρ
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ρ hρ using hrate ρ ⟨hρ.1, hρ.2.le⟩
  have h0 : HasFinitePartE e (fun ε => ψ ((ε / c) ^ ((e : ℝ)⁻¹))) 0 0 a := by
    refine ⟨by simp, ?_⟩
    exact (hψ.comp (tendsto_tail_radius he hc)).congr (fun ε => by simp)
  exact ((hasFinitePartLogE_unique he hQ (hasFinitePartE_iff_logE.1 h0)).1).symm

/-- The explicit leading coefficient. -/
noncomputable def leadF (F G : CircleFam E) (q e : ℕ) (x : E) (S w v₁ Ψ₁ : ℂ) (p : ℕ) (c : ℝ) : ℂ :=
  ((Pi.single (0 : ℤ) Ψ₁ : ℤ → ℂ) (0 - (p : ℤ)) + (-1) * ((Pi.single (0 : ℤ) (w * v₁) : ℤ → ℂ) (0 - (p : ℤ)) +
      (Pi.single (e : ℤ) (-(v₁ * w)) : ℤ → ℂ) (0 - (p : ℤ)) +
      w * cumC F q ((-(e : ℤ)).toNat + 0) x ((0 - (p : ℤ)) - (e : ℤ)) +
      (-(w * S)) * cumC G q 0 x (0 - (p : ℤ)))) -
    ((((-1) * (w * cumD F q x ((0 - (p : ℤ)) - (e : ℤ)) + (-(w * S)) * cumD G q x (0 - (p : ℤ)))) / (e : ℂ)) *
      (Real.log c : ℂ))

/-- The leading coefficient of the phase at a chord end. -/
theorem lead_coeff_formula (F G : CircleFam E) {x : E} (hx : x ∈ F.C) (hxG : x ∈ G.C) {e q : ℕ} (he : 0 < e)
    {c t₁ : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) (S w : ℂ)
    {V h Φ : ℝ → ℂ} (hVc : ContinuousOn V (Set.Ico t₁ 1)) (hVd : ∀ t ∈ Set.Ioo t₁ 1, HasDerivAt V (h t) t)
    (hh : ∀ t ∈ Set.Ico t₁ 1, h t = (tailRhoD e c t : ℂ) * lauG q (F.body x) (F.τs x) (tailRho e c t))
    (hΦc : ContinuousOn Φ (Set.Ico t₁ 1)) {vel : ℂ}
    (hΦd : ∀ t ∈ Set.Ioo t₁ 1, HasDerivAt Φ (V t * vel) t) (hw : w = -vel * (c : ℂ))
    (hG : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (e : ℤ) =
      S * lauG q (G.body x) (G.τs x) ρ)
    (p : ℕ) {K : ℝ} {a : ℂ}
    (hrate : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖(ρ : ℂ) ^ p * Φ (tOf e c ρ) - a‖ ≤ K * ρ) :
    a = leadF F G q e x S w (V t₁) (Φ t₁) p c := by
  classical
  obtain ⟨hvc, hvd, hv1⟩ := chord_pull_ode he hc hct hVc hVd hh
  have hs : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  set g' : ℝ → ℂ := fun ρ => V (tOf e c ρ) * (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1)) with hg'
  obtain ⟨hφc, hφd, hφ1⟩ := chord_pull_ode he hc hct hΦc hΦd (G := g') (fun t ht => by
    exact chord_pull_density he hc hct hw V t ht)
  obtain ⟨cJ, dJ, hExpJ, hcJ, hdJ⟩ := row0_exp_gen F G hx hxG q q hs S w (V t₁) 0 hvc hvd (by rw [hv1]) hG
  have hρc : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ≠ 0 := fun ρ hρ => by exact_mod_cast hρ.1.ne'
  have hUpc : ContinuousOn (fun ρ : ℝ => w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1)) (Set.Ioc 0 1) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ _ fun ρ hρ => Or.inl (hρc ρ hρ))
  have hg'c : ContinuousOn g' (Set.Ioc 0 1) := hvc.mul hUpc
  have hΨ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Φ (tOf e c δ) =
      Φ t₁ * (δ : ℂ) ^ (0 : ℤ) + (-1) * ∫ ρ in δ..1, V (tOf e c ρ) * (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1)) := by
    intro δ hδ hδ1
    have := prim_rep hφc hφd hg'c ⟨hδ, hδ1⟩
    rw [this, hφ1]
    show Φ t₁ - ∫ r in δ..1, V (tOf e c r) * (w * ((e : ℤ) : ℂ) * (r : ℂ) ^ ((e : ℤ) - 1)) = _
    simp
    try ring
  have hExpΨ := exp_congr (fun δ hδ hδ1 => (hΨ δ hδ hδ1).symm) (fun m => rfl) (fun m => rfl)
    (exp_add (exp_monomial (0 : ℤ) (Φ t₁) (((0 : ℕ) : ℤ) + 1)) (exp_smul hExpJ (-1)))
  have hExp := exp_mul_zpow hExpΨ (p : ℤ)
  have hr1 : (1 : ℤ) ≤ min (((0 : ℕ) : ℤ) + 1) (((0 : ℕ) : ℤ) + 1) + (p : ℤ) := by
    have : (0 : ℤ) ≤ (p : ℤ) := by positivity
    simp only [min_self]; omega
  have hrate' : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖(fun δ : ℝ => (δ : ℂ) ^ (p : ℤ) * Φ (tOf e c δ)) ρ - a‖ ≤ K * ρ := by
    intro ρ hρ
    simpa [zpow_natCast] using hrate ρ hρ
  have := lead_coeff_eq hExp hr1 he hc hrate'
  rw [this]
  simp only [leadF, hcJ, hdJ]
  try simp
  try ring

end CatalanCore.Uniform.Decay.Machine
