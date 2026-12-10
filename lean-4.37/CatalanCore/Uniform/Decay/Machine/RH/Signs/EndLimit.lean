module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex

/-- At a finite row end the inward sheet difference has zero imaginary limit.
Reality of the sum of the meeting sheets and of the spectator fixes the limit. -/
theorem simple_end_vertical_im_limit {e : ℝ} {y₀ y₁ y₂ : ℂ → ℂ}
    (hmeet : MeetAt (1 / 2) e y₀ y₂) (hpole : PoleAt 0 e y₁)
    (hreal : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (y₀ ((e : ℂ) + t) + y₂ ((e : ℂ) + t)).im = 0 ∧
      (y₁ ((e : ℂ) + t)).im = 0) :
    Tendsto (fun t : ℝ => -(y₁ ((e : ℂ) + (t : ℂ) * I) -
      y₀ ((e : ℂ) + (t : ℂ) * I)).im) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨a, b, ha, hb, hb0, hsheet⟩ := hmeet
  obtain ⟨c, hc, hp⟩ := hpole
  let qV : ℝ → ℂ := fun t => (e : ℂ) + (t : ℂ) * I
  let qR : ℝ → ℂ := fun t => (e : ℂ) + (t : ℂ)
  have hTV : Tendsto qV (𝓝[>] (0 : ℝ)) (𝓝 (e : ℂ)) := by
    have hC : ContinuousAt qV 0 := by dsimp [qV]; fun_prop
    have h0 : Tendsto qV (𝓝 (0 : ℝ)) (𝓝 (e : ℂ)) := by simpa [qV] using hC.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hTR : Tendsto qR (𝓝[>] (0 : ℝ)) (𝓝 (e : ℂ)) := by
    have hC : ContinuousAt qR 0 := by dsimp [qR]; fun_prop
    have h0 : Tendsto qR (𝓝 (0 : ℝ)) (𝓝 (e : ℂ)) := by simpa [qR] using hC.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hTV' : Tendsto qV (𝓝[>] (0 : ℝ)) (𝓝[≠] (e : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hTV, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change qV t ≠ (e : ℂ)
    intro he
    have hh := congrArg Complex.im he
    simp [qV] at hh
    exact (ne_of_gt ht) hh
  have hTR' : Tendsto qR (𝓝[>] (0 : ℝ)) (𝓝[≠] (e : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hTR, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change qR t ≠ (e : ℂ)
    intro he
    have hh := congrArg Complex.re he
    simp [qR] at hh
    exact (ne_of_gt ht) hh
  have hzero_limit {F : ℝ → ℝ} {v : ℝ} (hF : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 v))
      (hz : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), F t = 0) : v = 0 :=
    tendsto_nhds_unique hF
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
        (hz.mono fun t ht => ht.symm))
  have hareal : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (a (qR t)).im = 0 := by
    filter_upwards [hTR'.eventually hsheet, hreal] with t ht hrt
    have hy := ht (by simp [qR])
    have hh := hrt.1
    rw [hy.1, hy.2] at hh
    simp only [Complex.add_im, Complex.sub_im] at hh
    linarith
  have hcreal : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (c (qR t)).im = 0 := by
    filter_upwards [hTR'.eventually hp, hreal] with t ht hrt
    have hy := ht (by simp [qR])
    simpa only [ofReal_zero, zero_div, zero_add] using (congrArg Complex.im hy).symm.trans hrt.2
  have haim : (a e).im = 0 := hzero_limit
    ((Complex.continuous_im.continuousAt.comp ha.continuousAt).tendsto.comp hTR) hareal
  have hcim : (c e).im = 0 := hzero_limit
    ((Complex.continuous_im.continuousAt.comp hc.continuousAt).tendsto.comp hTR) hcreal
  have hpow : Tendsto (fun t : ℝ => (qV t - e) ^ (1 / 2 : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    have harg : Tendsto (fun t : ℝ => qV t - e) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      simpa using hTV.sub_const (e : ℂ)
    have hcp : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) (0 : ℂ) :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
    convert hcp.tendsto.comp harg using 1 <;> simp [Function.comp_def]
  have hy₀ : Tendsto (fun t : ℝ => y₀ (qV t)) (𝓝[>] 0) (𝓝 (a e)) := by
    have hlim := (ha.continuousAt.tendsto.comp hTV).add ((hb.continuousAt.tendsto.comp hTV).mul hpow)
    have heq : (fun t : ℝ => a (qV t) + b (qV t) * (qV t - e) ^ (1 / 2 : ℂ)) =ᶠ[𝓝[>] 0]
        (fun t : ℝ => y₀ (qV t)) := by
      filter_upwards [hTV'.eventually hsheet, self_mem_nhdsWithin] with t ht hpos
      exact (ht (by simpa [qV] using hpos.le)).1.symm
    have hlim' : Tendsto (fun t : ℝ => a (qV t) + b (qV t) * (qV t - e) ^ (1 / 2 : ℂ))
        (𝓝[>] 0) (𝓝 (a e)) := by simpa using hlim
    exact hlim'.congr' heq
  have hy₁ : Tendsto (fun t : ℝ => y₁ (qV t)) (𝓝[>] 0) (𝓝 (c e)) := by
    have heq : (fun t : ℝ => c (qV t)) =ᶠ[𝓝[>] 0] (fun t : ℝ => y₁ (qV t)) := by
      filter_upwards [hTV'.eventually hp, self_mem_nhdsWithin] with t ht hpos
      simpa only [ofReal_zero, zero_div, zero_add] using (ht (by simpa [qV] using hpos.le)).symm
    exact (hc.continuousAt.tendsto.comp hTV).congr' heq
  have hlim := ((Complex.continuous_im.tendsto (c e - a e)).comp (hy₁.sub hy₀)).neg
  simpa only [qV, Function.comp_apply, Pi.neg_apply, Complex.sub_im, hcim, haim, sub_self, neg_zero] using hlim

end CatalanCore.Uniform.Decay.Machine.RH




