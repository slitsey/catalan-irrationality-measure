module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXRow
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXDiff

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 end derivative, `dF / F`: the generic analytic pieces

(1) the finite part of a difference of two finite parts that converges; (2) the logarithmic variation of a
ratio (FTC for `Log (φ / φ₀)`); (3) uniform closeness of a family `u x ρ` near `x₀` from a uniform rate at `ρ → 0`
and joint continuity away from `0`; (4) continuity of a parametrised primitive; (5) the joint continuity of the
Laurent integrand of a `CircleFam`. -/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology MeasureTheory intervalIntegral Polynomial
open CatalanCore.Uniform.Decay.Machine.Eval

/-! ### (1) finite parts -/

theorem finitePart_sub_of_tendsto {e : ℕ} (he : 0 < e) {I I0 : ℝ → ℂ} {P P0 : ℂ[X]} {r r0 L L0 Lim : ℂ}
    (h : HasFinitePartE e I P r L) (h0 : HasFinitePartE e I0 P0 r0 L0)
    (hlim : Tendsto (fun ε => I ε - I0 ε) (𝓝[>] 0) (𝓝 Lim)) :
    finitePart I = finitePart I0 + Lim := by
  have h1 : HasFinitePartE e (fun ε => I ε - I0 ε) (P - P0) (r - r0) (L - L0) := by
    refine ⟨by simp [Polynomial.coeff_sub, h.1, h0.1], ?_⟩
    refine (h.2.sub h0.2).congr (fun ε => ?_)
    simp only [Polynomial.eval_sub]; ring
  have h2 : HasFinitePartE e (fun ε => I ε - I0 ε) 0 0 Lim := ⟨by simp, by simpa using hlim⟩
  have := (hasFinitePartE_unique he he h1 h2).2
  rw [finitePart_eqE he h, finitePart_eqE he h0]
  linear_combination this

/-! ### (2) the logarithmic variation of a ratio -/

theorem slit_of_close {z : ℂ} (h : ‖z - 1‖ ≤ 1 / 2) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
  have h2 : (z - 1).re = z.re - 1 := by simp
  rw [h2] at h1
  have := (abs_le.1 (h1.trans h)).1
  linarith

theorem log_ratio_integral {a τ : ℝ} (haτ : a ≤ τ) {φ φ0 d d0 : ℝ → ℂ}
    (hφc : ContinuousOn φ (Set.Icc a τ)) (hφ0c : ContinuousOn φ0 (Set.Icc a τ))
    (hφd : ∀ t ∈ Set.Ioo a τ, HasDerivAt φ (d t) t) (hφ0d : ∀ t ∈ Set.Ioo a τ, HasDerivAt φ0 (d0 t) t)
    (hne : ∀ t ∈ Set.Icc a τ, φ t ≠ 0) (hne0 : ∀ t ∈ Set.Icc a τ, φ0 t ≠ 0)
    (hslit : ∀ t ∈ Set.Icc a τ, φ t / φ0 t ∈ Complex.slitPlane)
    (hint : IntervalIntegrable (fun t => d t / φ t - d0 t / φ0 t) volume a τ) :
    ∫ t in a..τ, (d t / φ t - d0 t / φ0 t) = Complex.log (φ τ / φ0 τ) - Complex.log (φ a / φ0 a) := by
  have hcont : ContinuousOn (fun t => Complex.log (φ t / φ0 t)) (Set.Icc a τ) :=
    (hφc.div hφ0c hne0).clog hslit
  have hder : ∀ t ∈ Set.Ioo a τ, HasDerivAt (fun t => Complex.log (φ t / φ0 t))
      (d t / φ t - d0 t / φ0 t) t := by
    intro t ht
    have htc : t ∈ Set.Icc a τ := Set.Ioo_subset_Icc_self ht
    have h1 := (hφd t ht).div (hφ0d t ht) (hne0 t htc)
    have h2 := h1.clog_real (hslit t htc)
    refine h2.congr_deriv ?_
    have h3 : (φ / φ0) t = φ t / φ0 t := rfl
    have h4 := hne t htc
    have h5 := hne0 t htc
    rw [h3]
    field_simp
    try ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haτ hcont hder hint

/-! ### (3) uniform closeness -/

theorem uniform_close {X : Type*} [MetricSpace X] {B : Set X} (hB : IsCompact B) {x0 : X}
    {u : X → ℝ → ℂ} {a : X → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hrate : ∀ x ∈ B, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖u x ρ - a x‖ ≤ K * ρ)
    (hcont : ∀ ρ0 : ℝ, 0 < ρ0 → ContinuousOn (fun p : X × ℝ => u p.1 p.2) (B ×ˢ Set.Icc ρ0 1))
    (hx0 : x0 ∈ B) (ha : ContinuousWithinAt a B x0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[B] x0, x ∈ B ∧ ‖a x - a x0‖ ≤ ε ∧ ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖u x ρ - u x0 ρ‖ ≤ ε := by
  set ρ0 : ℝ := min 1 (ε / (4 * (K + 1))) with hρ0
  have hρ0pos : 0 < ρ0 := lt_min one_pos (by positivity)
  have hρ0le : ρ0 ≤ ε / (4 * (K + 1)) := min_le_right _ _
  have hρ01 : ρ0 ≤ 1 := min_le_left _ _
  have hucont := (hB.prod isCompact_Icc).uniformContinuousOn_of_continuous (hcont ρ0 hρ0pos)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hucont (ε / 2) (by positivity)
  have h1 : ∀ᶠ x in 𝓝[B] x0, dist (a x) (a x0) < ε / 2 := (Metric.tendsto_nhds.1 ha) (ε / 2) (by positivity)
  have h2 : ∀ᶠ x in 𝓝[B] x0, dist x x0 < δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x0 hδ)
  have h3 : ∀ᶠ x in 𝓝[B] x0, x ∈ B := self_mem_nhdsWithin
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  refine ⟨hx3, (le_of_lt (by simpa [dist_eq_norm] using hx1 : ‖a x - a x0‖ < ε / 2)).trans (by linarith), ?_⟩
  intro ρ hρ
  by_cases hle : ρ ≤ ρ0
  · have e1 := hrate x hx3 ρ hρ
    have e2 := hrate x0 hx0 ρ hρ
    have e3 : ‖a x - a x0‖ ≤ ε / 2 := le_of_lt (by simpa [dist_eq_norm] using hx1)
    have e4 : K * ρ ≤ K * ρ0 := mul_le_mul_of_nonneg_left hle hK
    have e5 : K * ρ0 ≤ ε / 4 := by
      calc K * ρ0 ≤ K * (ε / (4 * (K + 1))) := mul_le_mul_of_nonneg_left hρ0le hK
        _ = ε / 4 * (K / (K + 1)) := by field_simp
        _ ≤ ε / 4 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by linarith)]; linarith
        _ = ε / 4 := by ring
    calc ‖u x ρ - u x0 ρ‖ = ‖(u x ρ - a x) + (a x - a x0) - (u x0 ρ - a x0)‖ := by ring_nf
      _ ≤ ‖(u x ρ - a x) + (a x - a x0)‖ + ‖u x0 ρ - a x0‖ := norm_sub_le _ _
      _ ≤ ‖u x ρ - a x‖ + ‖a x - a x0‖ + ‖u x0 ρ - a x0‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ε := by linarith
  · have hle := not_le.1 hle
    have hmem : ((x, ρ) : X × ℝ) ∈ B ×ˢ Set.Icc ρ0 1 := ⟨hx3, hle.le, hρ.2⟩
    have hmem0 : ((x0, ρ) : X × ℝ) ∈ B ×ˢ Set.Icc ρ0 1 := ⟨hx0, hle.le, hρ.2⟩
    have := hδ' _ hmem _ hmem0 (by simpa [Prod.dist_eq] using hx2)
    simp only [dist_eq_norm] at this
    exact this.le.trans (by linarith)

/-! ### (4) a parametrised primitive -/

theorem cont_primitive {X : Type*} [MetricSpace X] {B : Set X} (hB : IsCompact B) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    {H : X → ℝ → ℂ} (hH : ContinuousOn (fun p : X × ℝ => H p.1 p.2) (B ×ˢ Set.Icc ρ0 1)) :
    ContinuousOn (fun p : X × ℝ => ∫ r in p.2..1, H p.1 r) (B ×ˢ Set.Icc ρ0 1) := by
  have hmap : Continuous (fun q : (X × ℝ) × ℝ => (q.1.1, (1 - q.1.2) * q.2 + q.1.2)) := by fun_prop
  have hg : ContinuousOn (fun q : (X × ℝ) × ℝ => H q.1.1 ((1 - q.1.2) * q.2 + q.1.2))
      ((B ×ˢ Set.Icc ρ0 1) ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine hH.comp hmap.continuousOn (fun q hq => ?_)
    obtain ⟨⟨hxB, hρ1, hρ2⟩, hs0, hs1⟩ := hq
    refine ⟨hxB, ?_, ?_⟩
    · nlinarith
    · nlinarith
  have h1 := continuousOn_integral (volume : Measure ℝ) (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))
    (hB.prod isCompact_Icc) (g := fun (p : X × ℝ) (s : ℝ) => H p.1 ((1 - p.2) * s + p.2)) hg
  have h2 : ContinuousOn (fun p : X × ℝ => (((1 - p.2 : ℝ)) : ℂ) *
      ∫ s in Set.Icc (0 : ℝ) 1, H p.1 ((1 - p.2) * s + p.2)) (B ×ˢ Set.Icc ρ0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.sub continuousOn_snd)).mul h1
  refine h2.congr (fun p hp => ?_)
  obtain ⟨-, hρ1, hρ2⟩ := hp
  show (∫ r in p.2..1, H p.1 r) = (((1 - p.2 : ℝ)) : ℂ) * ∫ s in Set.Icc (0 : ℝ) 1, H p.1 ((1 - p.2) * s + p.2)
  by_cases hp1 : p.2 = 1
  · simp [hp1]
  · have hc : (1 - p.2) ≠ 0 := sub_ne_zero.2 (Ne.symm hp1)
    have := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (fun r => H p.1 r) hc p.2
    have e1 : (1 - p.2) * 0 + p.2 = p.2 := by ring
    have e2 : (1 - p.2) * 1 + p.2 = 1 := by ring
    rw [e1, e2] at this
    have e3 : ∫ s in Set.Icc (0 : ℝ) 1, H p.1 ((1 - p.2) * s + p.2) =
        ∫ s in (0 : ℝ)..1, H p.1 ((1 - p.2) * s + p.2) := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [e3, this]
    simp only [Complex.real_smul]
    have : ((1 - p.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
    push_cast at this ⊢
    field_simp

/-- A function continuous on `(0, 1]` with derivative `g` is the integral of `g` from `ρ` to `1` away from `v 1`. -/
theorem prim_rep {v g : ℝ → ℂ} (hvc : ContinuousOn v (Set.Ioc 0 1))
    (hv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (g ρ) ρ) (hgc : ContinuousOn g (Set.Ioc 0 1))
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) : v ρ = v 1 - ∫ r in ρ..1, g r := by
  have hsub : Set.Icc ρ 1 ⊆ Set.Ioc 0 1 := fun r hr => ⟨lt_of_lt_of_le hρ.1 hr.1, hr.2⟩
  have hsubo : Set.Ioo ρ 1 ⊆ Set.Ioo 0 1 := fun r hr => ⟨lt_trans hρ.1 hr.1, hr.2⟩
  have hI : IntervalIntegrable g volume ρ 1 := (hgc.mono hsub).intervalIntegrable_of_Icc hρ.2
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ.2 (hvc.mono hsub)
    (fun r hr => hv r (hsubo hr)) hI
  rw [this]; ring

/-! ### (5) joint continuity of the Laurent integrand -/

section lau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Eval.CircleFam.lauG_joint (F : CircleFam E) (q : ℕ) :
    ContinuousOn (fun p : E × ℝ => lauG q (F.body p.1) (F.τs p.1) p.2) (F.C ×ˢ Set.Ioc (0 : ℝ) 1) := by
  have hl : ∀ m : ℕ, ContinuousOn (fun p : E × ℝ => F.lcoef q p.1 m) (F.C ×ˢ Set.Ioc (0 : ℝ) 1) := by
    intro m
    have : ContinuousOn (fun x : E => F.lcoef q x m) F.C := fun x hx =>
      (F.hasFDerivWithinAt_lcoef q hx m).continuousWithinAt
    exact this.comp continuousOn_fst (fun p hp => hp.1)
  have hcA : ContinuousOn (fun p : E × ℝ => F.cA q p.1 p.2) (F.C ×ˢ Set.Ioc (0 : ℝ) 1) :=
    (F.contOn_cA q).mono (Set.prod_mono le_rfl Set.Ioc_subset_Icc_self)
  have hsum : ContinuousOn (fun p : E × ℝ => (∑ m ∈ Finset.range q, F.lcoef q p.1 m * (((p.2 : ℝ) : ℂ) ^ (m + 1))⁻¹) +
      F.cA q p.1 p.2) (F.C ×ˢ Set.Ioc (0 : ℝ) 1) := by
    refine ContinuousOn.add (continuousOn_finsetSum _ fun m _ => (hl m).mul ?_) hcA
    refine ContinuousOn.inv₀ ?_ (fun p hp => pow_ne_zero _ (by exact_mod_cast hp.2.1.ne'))
    exact ((Complex.continuous_ofReal.comp continuous_snd).pow _).continuousOn
  refine hsum.congr (fun p hp => ?_)
  exact F.lauG_decomp q hp.1 hp.2.1 hp.2.2

end lau

end CatalanCore.Uniform.Decay.Machine
