module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Integrability

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology MeasureTheory Complex

/-- A soft sheet difference is integrable on a segment from the meeting point. -/
theorem soft_difference_intervalIntegrable {e : ℝ} {z : ℂ} {y₀ y₁ : ℂ → ℂ}
    (hz : 0 < z.im) (hm : MeetAt (1 / 2) e y₀ y₁)
    (h₀ : DifferentiableOn ℂ y₀ {w | 0 < w.im})
    (h₁ : DifferentiableOn ℂ y₁ {w | 0 < w.im}) :
    IntervalIntegrable (fun s : ℝ => (z - e) *
      (y₀ ((e : ℂ) + s * (z - e)) - y₁ ((e : ℂ) + s * (z - e)))) volume 0 1 := by
  let v : ℝ → ℂ := fun s => (e : ℂ) + s * (z - e)
  have hv : Continuous v := by dsimp [v]; fun_prop
  have hvim (s : ℝ) : (v s).im = s * z.im := by simp [v, Complex.mul_im]
  have hvpos {s : ℝ} (hs : 0 < s) : 0 < (v s).im := by rw [hvim]; positivity
  have hlim : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (e : ℂ)) := by
    simpa [v] using (hv.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝[≠] (e : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hlim, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    change v s ≠ (e : ℂ)
    intro hh
    have hi := congrArg Complex.im hh
    have hp := hvpos hs
    simp at hi
    linarith
  obtain ⟨a, b, ha, hb, hb0, heq⟩ := hm
  have hpow : Tendsto (fun s : ℝ => (v s - e) ^ (1 / 2 : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    have harg : Tendsto (fun s : ℝ => v s - e) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by simpa using hlim.sub_const (e : ℂ)
    have hcp : ContinuousAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) (0 : ℂ) :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
    convert hcp.tendsto.comp harg using 1 <;> simp [Function.comp_def]
  have hdiff : Tendsto (fun s : ℝ => y₀ (v s) - y₁ (v s)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    have hh : Tendsto (fun s : ℝ => 2 * b (v s) * (v s - e) ^ (1 / 2 : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      simpa using ((tendsto_const_nhds.mul (hb.continuousAt.tendsto.comp hlim)).mul hpow)
    apply hh.congr'
    filter_upwards [hlim'.eventually heq, self_mem_nhdsWithin] with s hs hspos
    obtain ⟨hleft, hright⟩ := hs (hvpos hspos).le
    rw [hleft, hright]
    ring
  apply intervalIntegrable_of_right_limit (c := 0)
  · intro s hs
    have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hc₀ := (h₀.differentiableAt (hopen.mem_nhds (hvpos hs.1))).continuousAt
    have hc₁ := (h₁.differentiableAt (hopen.mem_nhds (hvpos hs.1))).continuousAt
    exact (continuousAt_const.mul ((hc₀.comp hv.continuousAt).sub (hc₁.comp hv.continuousAt))).continuousWithinAt
  · simpa using tendsto_const_nhds.mul hdiff

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

