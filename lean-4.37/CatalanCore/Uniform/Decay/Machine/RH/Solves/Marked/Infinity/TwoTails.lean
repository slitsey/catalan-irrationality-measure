module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.TailSides

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric MeasureTheory Bornology

noncomputable def twoTails (f : ℂ → ℂ) (T : ℝ) (b c z : ℂ) : ℂ :=
  b * tailPrimitive f T z + c * negativeTail (fun w => f (-w)) T z

theorem twoTails_positive_germ {T : ℝ} (hT : 0 ≤ T) {U : Set ℂ} (hU : IsOpen U)
    (hsource : ∀ t ∈ Icc (0 : ℝ) T, (t : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hfr : AnalyticOnNhd ℂ (fun w => f (-w)) U)
    {L : NNReal} (hL : LipschitzOnWith L f U)
    {x : ℝ} (hx : 0 < x) (hxT : x⁻¹ < T) (b c : ℂ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → twoTails f T b c z = H z) ∧
      (z.im < 0 → twoTails f T b c z + 2 * Real.pi * I * b * z⁻¹ ^ 2 * f z⁻¹ = H z) := by
  obtain ⟨G, hG, hrel⟩ := tailPrimitive_positive_germ hU hsource hf hL ⟨inv_pos.mpr hx, hxT⟩
  have hN := negativeTail_analytic_positive hT hsource hfr hx
  refine ⟨fun z => b * G z + c * negativeTail (fun w => f (-w)) T z,
    (analyticAt_const.mul hG).add (analyticAt_const.mul hN), ?_⟩
  intro z
  constructor
  · intro hz
    dsimp only [twoTails]
    rw [(hrel z).1 hz]
  · intro hz
    have hh := (hrel z).2 hz
    dsimp only [twoTails]
    linear_combination b * hh

theorem twoTails_negative_germ {T : ℝ} (hT : 0 ≤ T) {U : Set ℂ} (hU : IsOpen U)
    (hsource : ∀ t ∈ Icc (0 : ℝ) T, (t : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hfr : AnalyticOnNhd ℂ (fun w => f (-w)) U)
    {L : NNReal} (hLr : LipschitzOnWith L (fun w => f (-w)) U)
    {x : ℝ} (hx : x < 0) (hxT : (-x)⁻¹ < T) (b c : ℂ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → twoTails f T b c z = H z) ∧
      (z.im < 0 → twoTails f T b c z + 2 * Real.pi * I * c * z⁻¹ ^ 2 * f z⁻¹ = H z) := by
  obtain ⟨G, hG, hrel⟩ := negativeTail_germ hU hsource hfr hLr ⟨inv_pos.mpr (neg_pos.mpr hx), hxT⟩
  have hP := tailPrimitive_analytic_negative hT hsource hf hx
  refine ⟨fun z => b * tailPrimitive f T z + c * G z,
    (analyticAt_const.mul hP).add (analyticAt_const.mul hG), ?_⟩
  intro z
  constructor
  · intro hz
    dsimp only [twoTails]
    rw [(hrel z).1 hz]
  · intro hz
    have hh := (hrel z).2 hz
    simp only [neg_neg] at hh
    dsimp only [twoTails]
    linear_combination c * hh

#print axioms twoTails_positive_germ
#print axioms twoTails_negative_germ

theorem neg_nonreal_infinity : Tendsto (fun z : ℂ => -z)
    (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) := by
  have hC : Tendsto (fun z : ℂ => -z) (cobounded ℂ) (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp (by simpa only [norm_neg] using tendsto_norm_cobounded_atTop (E := ℂ))
  apply tendsto_inf.mpr
  refine ⟨hC.mono_left inf_le_left, tendsto_principal.mpr ?_⟩
  simp only [eventually_inf_principal]
  exact Eventually.of_forall (fun z hz => by
    simpa only [mem_setOf_eq, Complex.neg_im, neg_ne_zero] using hz)

theorem twoTails_limit {T : ℝ} (hT : 0 < T) {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hsource : ∀ t ∈ Icc (0 : ℝ) T, (t : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hfr : AnalyticOnNhd ℂ (fun w => f (-w)) U)
    (hf0 : f 0 = 0) {L : NNReal} (hL : LipschitzOnWith L f U)
    (hLr : LipschitzOnWith L (fun w => f (-w)) U) (b c : ℂ) :
    Tendsto (twoTails f T b c) (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hP := tailPrimitive_limit hT hU h0 hsource hf hf0 hL
  have hR := tailPrimitive_limit hT hU h0 hsource hfr (by simpa only [neg_zero] using hf0) hLr
  have hN := (hR.comp neg_nonreal_infinity).neg
  have ht := (hP.const_mul b).add (hN.const_mul c)
  simp only [neg_zero, mul_zero, add_zero] at ht
  exact ht

theorem twoTails_holo {T : ℝ} (hT : 0 ≤ T) {U : Set ℂ}
    (hsource : ∀ t ∈ Icc (0 : ℝ) T, (t : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hfr : AnalyticOnNhd ℂ (fun w => f (-w)) U)
    (b c : ℂ) : DifferentiableOn ℂ (twoTails f T b c) {z | z.im ≠ 0} := by
  have hop : IsOpen {w : ℂ | w.im ≠ 0} := isClosed_singleton.isOpen_compl.preimage Complex.continuous_im
  have hP := tailPrimitive_holo hT hsource hf
  have hR := tailPrimitive_holo hT hsource hfr
  intro z hz
  have hPa := hP.differentiableAt (hop.mem_nhds hz)
  have hzN : (-z).im ≠ 0 := by simpa only [mem_setOf_eq, Complex.neg_im, neg_ne_zero] using hz
  have hRa := hR.differentiableAt (hop.mem_nhds hzN)
  exact (((differentiableAt_const b).mul hPa).add
    ((differentiableAt_const c).mul ((hRa.comp z differentiableAt_id.neg).neg))).differentiableWithinAt

theorem twoTails_norm_le {f : ℂ → ℂ} {T : ℝ} {b c z : ℂ} {B : ℝ}
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hP : ‖tailPrimitive f T z‖ ≤ B)
    (hN : ‖tailPrimitive (fun w => f (-w)) T (-z)‖ ≤ B) : ‖twoTails f T b c z‖ ≤ 2 * B := by
  have h1 : ‖b * tailPrimitive f T z‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (by simpa only [one_mul] using hP)
  have h2 : ‖c * negativeTail (fun w => f (-w)) T z‖ ≤ B := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
    simpa only [one_mul, negativeTail, norm_neg] using hN
  exact (norm_add_le _ _).trans (by linarith)

#print axioms twoTails_limit
#print axioms twoTails_holo

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
