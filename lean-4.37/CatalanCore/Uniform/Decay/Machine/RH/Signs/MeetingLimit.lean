module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Complex MeasureTheory

/-- The difference of the two sheets at a simple meeting tends to zero
along every punctured closed-upper approach. -/
theorem simple_meeting_difference_tendsto {e : ℝ} {y₀ y₁ : ℂ → ℂ}
    (hmeet : MeetAt (1 / 2) e y₀ y₁) {X : Type*} {L : Filter X} {q : X → ℂ}
    (hq : Tendsto q L (𝓝 (e : ℂ)))
    (hne : ∀ᶠ t in L, q t ≠ (e : ℂ)) (hup : ∀ᶠ t in L, 0 ≤ (q t).im) :
    Tendsto (fun t => y₀ (q t) - y₁ (q t)) L (𝓝 (0 : ℂ)) := by
  obtain ⟨a, b, ha, hb, hb0, he⟩ := hmeet
  have hqp : Tendsto q L (𝓝[≠] (e : ℂ)) := tendsto_nhdsWithin_iff.mpr ⟨hq, hne⟩
  have harg : Tendsto (fun t => q t - e) L (𝓝 (0 : ℂ)) := by simpa using hq.sub_const (e : ℂ)
  have hcp : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) (0 : ℂ) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
  have hpow : Tendsto (fun t => (q t - e) ^ (1 / 2 : ℂ)) L (𝓝 (0 : ℂ)) := by
    convert hcp.tendsto.comp harg using 1 <;> simp [Function.comp_def]
  have hlim := ((tendsto_const_nhds (x := (2 : ℂ))).mul (hb.continuousAt.tendsto.comp hq)).mul hpow
  have hlim' : Tendsto (fun t => (2 : ℂ) * b (q t) * (q t - e) ^ (1 / 2 : ℂ)) L (𝓝 (0 : ℂ)) := by
    simpa only [mul_zero, Function.comp_apply] using hlim
  apply hlim'.congr'
  filter_upwards [hqp.eventually he, hup] with t ht htu
  rw [(ht htu).1, (ht htu).2]
  ring

/-- A finite one-sided endpoint limit supplies interval integrability, even
when the function has an arbitrary value at the endpoint. -/
theorem intervalIntegrable_of_continuousAt_Ioc_of_tendsto_zero {f : ℝ → ℂ} {v : ℂ}
    (hc : ∀ t ∈ Ioc (0 : ℝ) 1, ContinuousAt f t)
    (hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 v)) : IntervalIntegrable f volume 0 1 := by
  classical
  let g : ℝ → ℂ := Function.update f 0 v
  have hgc : ContinuousOn g (Icc (0 : ℝ) 1) := by
    rw [continuousOn_update_iff]
    constructor
    · intro t ht
      have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm (by simpa using ht.2))
      exact (hc t ⟨ht0, ht.1.2⟩).continuousWithinAt
    · intro _
      apply hlim.mono_left
      apply nhdsWithin_mono
      intro t ht
      exact lt_of_le_of_ne ht.1.1 (Ne.symm (by simpa using ht.2))
  have hgi : IntervalIntegrable g volume 0 1 := hgc.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  apply (intervalIntegrable_congr_uIoo (f := g) (g := f) ?_).mp hgi
  intro t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa using ht
  exact Function.update_of_ne (ne_of_gt ht'.1) v f

/-- The straight-segment band differential is integrable at its simple initial end. -/
theorem simple_meeting_segment_integrable {e : ℝ} {y₀ y₁ : ℂ → ℂ}
    (hmeet : MeetAt (1 / 2) e y₀ y₁)
    (hy₀ : DifferentiableOn ℂ y₀ {z | 0 < z.im})
    (hy₁ : DifferentiableOn ℂ y₁ {z | 0 < z.im})
    {z : ℂ} (hz : 0 < z.im) :
    IntervalIntegrable (fun t : ℝ => (z - e) *
      (y₀ ((e : ℂ) + (t : ℂ) * (z - e)) - y₁ ((e : ℂ) + (t : ℂ) * (z - e)))) volume 0 1 := by
  let q : ℝ → ℂ := fun t => (e : ℂ) + (t : ℂ) * (z - e)
  have hqc : Continuous q := by dsimp [q]; fun_prop
  have hqim (t : ℝ) : (q t).im = t * z.im := by simp [q]
  have hq0 : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (e : ℂ)) := by
    simpa [q] using (hqc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hqn : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), q t ≠ (e : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht he
    have hi : 0 < (q t).im := by rw [hqim]; exact mul_pos ht hz
    have hh : (0 : ℝ) < 0 := by simpa only [he, Complex.ofReal_im] using hi
    exact (lt_irrefl (0 : ℝ)) hh
  have hqu : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (q t).im := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hqim]
    exact mul_nonneg ht.le hz.le
  have hl := simple_meeting_difference_tendsto hmeet hq0 hqn hqu
  apply intervalIntegrable_of_continuousAt_Ioc_of_tendsto_zero (v := (0 : ℂ))
  · intro t ht
    have hqt : 0 < (q t).im := by rw [hqim]; exact mul_pos ht.1 hz
    have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have h0 := (hy₀.differentiableAt (hopen.mem_nhds hqt)).continuousAt.comp hqc.continuousAt
    have h1 := (hy₁.differentiableAt (hopen.mem_nhds hqt)).continuousAt.comp hqc.continuousAt
    exact continuousAt_const.mul (h0.sub h1)
  · simpa only [mul_zero] using tendsto_const_nhds.mul hl

end CatalanCore.Uniform.Decay.Machine.RH


