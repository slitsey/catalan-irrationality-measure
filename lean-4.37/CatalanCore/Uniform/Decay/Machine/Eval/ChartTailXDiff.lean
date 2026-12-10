module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-!# DF05 fp-x: abstract tools for the x-differentiability of the chart finite part

Curve-free. (1) `hasFDerivWithinAt_of_root`: a root map that is continuous within `C` of a differentiable
equation with invertible `v`-partial is differentiable within `C` (difference quotient). (2)
`hasFDerivWithinAt_integral`: differentiation under an integral over a compact parameter set, within a
compact convex set, when the derivative is jointly continuous. (3) `continuousOn_root`: the root of a continuous
equation that is unique in a compact set is a continuous function of the parameters.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology Asymptotics MeasureTheory

/-! ## (1) Differentiability of a continuous root -/

theorem hasFDerivWithinAt_of_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E × ℂ → ℂ} {D : E × ℂ →L[ℝ] ℂ} {C : Set E} {x0 : E} {v : E → ℂ}
    (hΦ : HasFDerivAt Φ D (x0, v x0)) {m : ℂ} (hm : m ≠ 0)
    (hD : ∀ h : ℂ, D (0, h) = m * h)
    (hv : ContinuousWithinAt v C x0) (hroot : ∀ x ∈ C, Φ (x, v x) = 0) (hx0 : x0 ∈ C) :
    HasFDerivWithinAt v (-(m⁻¹) • D.comp (ContinuousLinearMap.inl ℝ E ℂ)) C x0 := by
  set A : E →L[ℝ] ℂ := D.comp (ContinuousLinearMap.inl ℝ E ℂ) with hA
  have hDsplit : ∀ (p : E) (h : ℂ), D (p, h) = A p + m * h := by
    intro p h
    have : ((p, h) : E × ℂ) = (p, 0) + (0, h) := by simp
    rw [this, map_add, hD]
    simp [hA]
  have hφ : Tendsto (fun x => (x, v x)) (𝓝[C] x0) (𝓝 (x0, v x0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hv
  have hr := hΦ.isLittleO.comp_tendsto hφ
  have hΦ0 : Φ (x0, v x0) = 0 := hroot x0 hx0
  have hNpos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  set a : ℝ := ‖A‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  -- on C the remainder is `-(A δ + m u)`
  have hrC : ∀ x ∈ C, Φ (x, v x) - Φ (x0, v x0) - D ((x, v x) - (x0, v x0)) =
      -(A (x - x0) + m * (v x - v x0)) := by
    intro x hx
    rw [hroot x hx, hΦ0, Prod.mk_sub_mk, hDsplit]
    ring
  set K : ℝ := 2 * a / ‖m‖ + 1 with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * a / ‖m‖ := by positivity
    linarith
  have hbig : (fun x => (x, v x) - (x0, v x0)) =O[𝓝[C] x0] fun x => x - x0 := by
    refine Asymptotics.IsBigO.of_bound K ?_
    have hb := hr.def (c := ‖m‖ / 2) (by positivity)
    filter_upwards [hb, self_mem_nhdsWithin] with x hx hxC
    simp only [Function.comp_apply] at hx
    rw [hrC x hxC, norm_neg, Prod.mk_sub_mk, Prod.norm_def] at hx
    rw [Prod.mk_sub_mk, Prod.norm_def]
    dsimp only at hx ⊢
    set δ := ‖x - x0‖ with hδ
    set u := ‖v x - v x0‖ with hu
    have hδ0 : 0 ≤ δ := norm_nonneg _
    have hu0 : 0 ≤ u := norm_nonneg _
    have h1 : ‖m‖ * u ≤ ‖A (x - x0) + m * (v x - v x0)‖ + a * δ := by
      have := norm_sub_le (m * (v x - v x0)) (-(A (x - x0)))
      have e : m * (v x - v x0) = (A (x - x0) + m * (v x - v x0)) - A (x - x0) := by ring
      calc ‖m‖ * u = ‖m * (v x - v x0)‖ := by rw [norm_mul]
        _ = ‖(A (x - x0) + m * (v x - v x0)) - A (x - x0)‖ := by rw [← e]
        _ ≤ ‖A (x - x0) + m * (v x - v x0)‖ + ‖A (x - x0)‖ := norm_sub_le _ _
        _ ≤ ‖A (x - x0) + m * (v x - v x0)‖ + a * δ := by
            gcongr
            exact A.le_opNorm _
    have hu' : u ≤ K * δ := by
      rcases le_total u δ with h | h
      · have : δ ≤ K * δ := by nlinarith
        linarith
      · have hmax : max δ u = u := max_eq_right h
        rw [hmax] at hx
        have h2 : ‖m‖ / 2 * u ≤ a * δ := by nlinarith
        have h3 : u ≤ 2 * a / ‖m‖ * δ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
          nlinarith
        have h4 : 2 * a / ‖m‖ * δ ≤ K * δ := by
          rw [hK]; nlinarith
        linarith
    rw [max_le_iff]
    refine ⟨?_, hu'⟩
    nlinarith
  have hsmall : (fun x => Φ (x, v x) - Φ (x0, v x0) - D ((x, v x) - (x0, v x0))) =o[𝓝[C] x0]
      fun x => x - x0 := hr.trans_isBigO hbig
  rw [hasFDerivWithinAt_iff_isLittleO]
  have h2 := hsmall.const_mul_left (-(m⁻¹))
  refine h2.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with x hxC
  rw [hrC x hxC]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

/-! ## (3) A unique root in a compact set is continuous -/

theorem continuousOn_root {X : Type*} [TopologicalSpace X] {C : Set X} {Wset : Set ℂ}
    (hW : IsCompact Wset) {Φ : X × ℂ → ℂ} (hΦ : ContinuousOn Φ (C ×ˢ Wset)) {v : X → ℂ}
    (hvW : ∀ x ∈ C, v x ∈ Wset) (hroot : ∀ x ∈ C, Φ (x, v x) = 0)
    (huniq : ∀ x ∈ C, ∀ u ∈ Wset, Φ (x, u) = 0 → u = v x) : ContinuousOn v C := by
  intro x0 hx0
  rw [ContinuousWithinAt, Filter.tendsto_iff_ultrafilter]
  intro g hg
  have hgC : ∀ᶠ x in (g : Filter X), x ∈ C := by
    have : (g : Filter X) ≤ 𝓟 C := hg.trans inf_le_right
    exact (le_principal_iff.mp this)
  have hmapW : (g.map v : Filter ℂ) ≤ 𝓟 Wset := by
    rw [le_principal_iff]
    exact (Ultrafilter.mem_map.mpr (by
      filter_upwards [hgC] with x hx using hvW x hx))
  obtain ⟨u, huW, hu⟩ := hW.ultrafilter_le_nhds (g.map v) hmapW
  have hg0 : (g : Filter X) ≤ 𝓝 x0 := hg.trans nhdsWithin_le_nhds
  have hu' : Tendsto v (g : Filter X) (𝓝 u) := by
    rw [Tendsto, ← Ultrafilter.coe_map]; exact hu
  have hpair : Tendsto (fun x => (x, v x)) (g : Filter X) (𝓝[C ×ˢ Wset] (x0, u)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (tendsto_id'.mpr hg0).prodMk_nhds hu'
    · filter_upwards [hgC] with x hx using ⟨hx, hvW x hx⟩
  have hlim : Tendsto (fun x => Φ (x, v x)) (g : Filter X) (𝓝 (Φ (x0, u))) :=
    ((hΦ (x0, u) ⟨hx0, huW⟩).tendsto).comp hpair
  have hz : Tendsto (fun x => Φ (x, v x)) (g : Filter X) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hgC] with x hx using (hroot x hx).symm
  have hΦu : Φ (x0, u) = 0 := tendsto_nhds_unique hlim hz
  have hueq : u = v x0 := huniq x0 hx0 u huW hΦu
  rw [← hueq]
  exact hu

/-! ## (2) Differentiation under an integral within a compact convex set -/

theorem hasFDerivWithinAt_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Type*} [MetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    (μ : Measure T) [IsFiniteMeasureOnCompacts μ] {K : Set T} (hK : IsCompact K)
    {C : Set E} (hC : IsCompact C) (hconv : Convex ℝ C)
    {f : E → T → ℂ} {f' : E → T → E →L[ℝ] ℂ}
    (hf : ∀ θ ∈ K, ∀ x ∈ C, HasFDerivWithinAt (fun y => f y θ) (f' x θ) C x)
    (hfc : ∀ x ∈ C, ContinuousOn (f x) K)
    (hf'c : ContinuousOn (fun p : E × T => f' p.1 p.2) (C ×ˢ K))
    {x0 : E} (hx0 : x0 ∈ C) :
    HasFDerivWithinAt (fun x => ∫ θ in K, f x θ ∂μ) (∫ θ in K, f' x0 θ ∂μ) C x0 := by
  have hint : ∀ x ∈ C, IntegrableOn (f x) K μ := fun x hx => (hfc x hx).integrableOn_compact hK
  have hf'x : ContinuousOn (fun θ => f' x0 θ) K := by
    refine hf'c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hx0, hθ⟩)
  have hint' : IntegrableOn (fun θ => f' x0 θ) K μ := hf'x.integrableOn_compact hK
  have happly : (∫ θ in K, f' x0 θ ∂μ) = fun h => ∫ θ in K, f' x0 θ h ∂μ := by
    funext h
    exact ContinuousLinearMap.integral_apply hint' h
  have hucont := hC.prod hK |>.uniformContinuousOn_of_continuous hf'c
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set M : ℝ := μ.real K with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  set c : ℝ := ε / (M + 1) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hucont c hc0
  have hev : ∀ᶠ x in 𝓝[C] x0, x ∈ C ∧ dist x x0 < δ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds x0 hδ)]
      with x hx hb using ⟨hx, Metric.mem_ball.mp hb⟩
  filter_upwards [hev] with x ⟨hxC, hxd⟩
  set s : Set E := C ∩ Metric.ball x0 δ with hs
  have hsconv : Convex ℝ s := hconv.inter (convex_ball x0 δ)
  have hxs : x ∈ s := ⟨hxC, hxd⟩
  have hx0s : x0 ∈ s := ⟨hx0, Metric.mem_ball_self hδ⟩
  have hpt : ∀ θ ∈ K, ‖f x θ - f x0 θ - f' x0 θ (x - x0)‖ ≤ c * ‖x - x0‖ := by
    intro θ hθ
    have hd : ∀ y ∈ s, HasFDerivWithinAt (fun y => f y θ - f' x0 θ y) (f' y θ - f' x0 θ) s y := by
      intro y hy
      exact ((hf θ hθ y hy.1).mono Set.inter_subset_left).sub (f' x0 θ).hasFDerivWithinAt
    have hb : ∀ y ∈ s, ‖f' y θ - f' x0 θ‖ ≤ c := by
      intro y hy
      have := hδ' (y, θ) ⟨hy.1, hθ⟩ (x0, θ) ⟨hx0, hθ⟩ (by
        rw [Prod.dist_eq]; simpa using Metric.mem_ball.mp hy.2)
      simpa [dist_eq_norm] using this.le
    have := hsconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb hx0s hxs
    have e : f x θ - f x0 θ - f' x0 θ (x - x0) =
        (f x θ - f' x0 θ x) - (f x0 θ - f' x0 θ x0) := by rw [map_sub]; ring
    rw [e]; exact this
  have hf'app : ContinuousOn (fun θ => f' x0 θ (x - x0)) K := hf'x.clm_apply continuousOn_const
  have hI1 : IntegrableOn (fun θ => f' x0 θ (x - x0)) K μ := hf'app.integrableOn_compact hK
  have hI2 : IntegrableOn (fun θ => f x θ - f x0 θ) K μ := (hint x hxC).sub (hint x0 hx0)
  have hsplit : (∫ θ in K, f x θ ∂μ) - (∫ θ in K, f x0 θ ∂μ) - (∫ θ in K, f' x0 θ ∂μ) (x - x0) =
      ∫ θ in K, (f x θ - f x0 θ - f' x0 θ (x - x0)) ∂μ := by
    rw [happly, integral_sub hI2 hI1, integral_sub (hint x hxC) (hint x0 hx0)]
  show ‖(∫ θ in K, f x θ ∂μ) - (∫ θ in K, f x0 θ ∂μ) - (∫ θ in K, f' x0 θ ∂μ) (x - x0)‖ ≤
    ε * ‖x - x0‖
  rw [hsplit]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := K) (hK.measure_lt_top)
    (f := fun θ => f x θ - f x0 θ - f' x0 θ (x - x0)) (C := c * ‖x - x0‖) hpt
  refine hb.trans ?_
  have hcM : c * M ≤ ε := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc c * ‖x - x0‖ * μ.real K = (c * M) * ‖x - x0‖ := by rw [hM]; ring
    _ ≤ ε * ‖x - x0‖ := by gcongr

/-! ## (4) Continuity of a parametrised integral -/

theorem continuousOn_integral {P T F : Type*} [MetricSpace P] [MetricSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure T) [IsFiniteMeasureOnCompacts μ] {K : Set T} (hK : IsCompact K) {S : Set P}
    (hS : IsCompact S) {g : P → T → F} (hg : ContinuousOn (fun p : P × T => g p.1 p.2) (S ×ˢ K)) :
    ContinuousOn (fun p => ∫ θ in K, g p θ ∂μ) S := by
  intro p0 hp0
  have hint : ∀ p ∈ S, IntegrableOn (g p) K μ := by
    intro p hp
    have : ContinuousOn (g p) K :=
      hg.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hp, hθ⟩)
    exact this.integrableOn_compact hK
  have hucont := hS.prod hK |>.uniformContinuousOn_of_continuous hg
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set M : ℝ := μ.real K with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  set c : ℝ := ε / (2 * (M + 1)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hucont c hc0
  refine ⟨δ, hδ, fun p hp hpd => ?_⟩
  rw [dist_eq_norm, ← integral_sub (hint p hp) (hint p0 hp0)]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := K) (hK.measure_lt_top)
    (f := fun θ => g p θ - g p0 θ) (C := c) (fun θ hθ => by
      have := hδ' (p, θ) ⟨hp, hθ⟩ (p0, θ) ⟨hp0, hθ⟩ (by
        rw [Prod.dist_eq]; simpa using hpd)
      simpa [dist_eq_norm] using this.le)
  refine lt_of_le_of_lt hb ?_
  have : c * M < ε := by
    rw [hc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact this

/-! ## (5) The derivative of a continuous root of a `C^1` equation -/

theorem rootFamily_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : Set X}
    {Φ : X × ℂ → ℂ} (hΦ : ContDiff ℝ 1 Φ)
    (hlin : ∀ (p : X) (v h : ℂ), fderiv ℝ Φ (p, v) (0, h) = fderiv ℝ Φ (p, v) (0, 1) * h)
    {w : X → ℂ} (hroot : ∀ p ∈ Ω, Φ (p, w p) = 0)
    (hm0 : ∀ p ∈ Ω, fderiv ℝ Φ (p, w p) (0, 1) ≠ 0) (hwc : ContinuousOn w Ω) :
    (∀ p ∈ Ω, HasFDerivWithinAt w
      (-(fderiv ℝ Φ (p, w p) (0, 1))⁻¹ • (fderiv ℝ Φ (p, w p)).comp (ContinuousLinearMap.inl ℝ X ℂ))
      Ω p) ∧
    ContinuousOn (fun p => -(fderiv ℝ Φ (p, w p) (0, 1))⁻¹ •
      (fderiv ℝ Φ (p, w p)).comp (ContinuousLinearMap.inl ℝ X ℂ)) Ω := by
  have hdiff : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  refine ⟨fun p hp => ?_, ?_⟩
  · have hD := (hdiff (p, w p)).hasFDerivAt
    exact hasFDerivWithinAt_of_root (hΦ := hD) (hm0 p hp) (hlin p (w p)) (hwc p hp) hroot hp
  · have hF : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
    have hg : ContinuousOn (fun p => fderiv ℝ Φ (p, w p)) Ω :=
      hF.comp_continuousOn (continuousOn_id.prodMk hwc)
    have hcomp : ContinuousOn (fun p => (fderiv ℝ Φ (p, w p)).comp (ContinuousLinearMap.inl ℝ X ℂ)) Ω :=
      ((ContinuousLinearMap.compL ℝ X (X × ℂ) ℂ).flip
        (ContinuousLinearMap.inl ℝ X ℂ)).continuous.comp_continuousOn hg
    have hm : ContinuousOn (fun p => fderiv ℝ Φ (p, w p) (0, 1)) Ω :=
      (ContinuousLinearMap.apply ℝ ℂ ((0, 1) : X × ℂ)).continuous.comp_continuousOn hg
    exact ((hm.inv₀ hm0).neg).smul hcomp

end CatalanCore.Uniform.Decay.Machine.Eval
