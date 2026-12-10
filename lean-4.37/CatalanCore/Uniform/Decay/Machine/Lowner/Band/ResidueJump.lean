module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Residue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem log_sub_continuousWithinAt_upper {j r : ℝ} (hr : r ≠ j) :
    ContinuousWithinAt (fun w : ℂ => Complex.log (w-j)) upper (r : ℂ) := by
  have hs : ContinuousAt (fun w : ℂ => w-(j : ℂ)) (r : ℂ) := continuousAt_id.sub continuousAt_const
  by_cases hjr : j < r
  · apply (hs.clog ?_).continuousWithinAt
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa only [Complex.sub_re,Complex.ofReal_re] using sub_pos.mpr hjr
  · have hlt : r < j := lt_of_le_of_ne (le_of_not_gt hjr) hr
    have hl := Complex.continuousWithinAt_log_of_re_neg_of_im_zero
      (show ((r : ℂ)-j).re < 0 by simpa using sub_neg.mpr hlt)
      (show ((r : ℂ)-j).im = 0 by simp)
    have ht : Tendsto (fun w : ℂ => w-(j : ℂ)) (𝓝[upper] (r : ℂ))
        (𝓝[{z : ℂ | 0 ≤ z.im}] ((r : ℂ)-j)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hs.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      simpa only [mem_setOf_eq,Complex.sub_im,Complex.ofReal_im,sub_zero] using (le_of_lt hw)
    exact hl.tendsto.comp ht

/-- The imaginary boundary trace has the literal half-order jump. Its real
logarithmic divergence does not require a phase value at the charge. -/
theorem logarithmic_boundary_phase_formula {Θ K : ℂ → ℂ} {j : ℝ} {k : ℤ}
    (hK : AnalyticAt ℂ K (j : ℂ))
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ), 2*Θ w = (k : ℂ)*Complex.log (w-j)+K w) :
    ∀ᶠ r : ℝ in 𝓝 j, r ≠ j →
      2*(boundaryTrace Θ r).im = (if r < j then (k : ℝ)*Real.pi else 0)+(K (r : ℂ)).im := by
  have hl := eventually_nhds_nhdsWithin.mpr he
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.eventually (hl.and hK.eventually_analyticAt)
  filter_upwards [ht] with r hr hrj
  let V : ℂ → ℂ := fun w => ((k : ℂ)*Complex.log (w-j)+K w)/2
  have hv : ContinuousWithinAt V upper (r : ℂ) :=
    ((continuousWithinAt_const.mul (log_sub_continuousWithinAt_upper hrj)).add
      hr.2.continuousAt.continuousWithinAt).div_const 2
  have hEq : V =ᶠ[𝓝[upper] (r : ℂ)] Θ := by
    filter_upwards [hr.1] with w hw
    dsimp only [V]
    linear_combination -hw/2
  have hval : boundaryTrace Θ r = V r := extendFrom_eq (real_mem_closure_upper r)
    (hv.tendsto.congr' hEq)
  rw [hval]
  dsimp only [V]
  have hlog : (Complex.log ((r : ℂ)-j)).im = if r < j then Real.pi else 0 := by
    rw [Complex.log_im,show (r : ℂ)-j = ((r-j : ℝ) : ℂ) by push_cast; rfl]
    by_cases hlt : r < j
    · rw [if_pos hlt,Complex.arg_ofReal_of_neg (sub_neg.mpr hlt)]
    · rw [if_neg hlt,Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr (le_of_not_gt hlt))]
  simp only [Complex.div_ofNat_im,Complex.add_im,Complex.mul_im,Complex.intCast_re,
    Complex.intCast_im,zero_mul,add_zero,hlog]
  split_ifs <;> ring

theorem logarithmic_phase_one_sided_limits {Θ K : ℂ → ℂ} {j : ℝ} {k : ℤ}
    (hK : AnalyticAt ℂ K (j : ℂ))
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ), 2*Θ w = (k : ℂ)*Complex.log (w-j)+K w) :
    Tendsto (fun r : ℝ => (boundaryTrace Θ r).im) (𝓝[<] j)
      (𝓝 (((k : ℝ)*Real.pi+(K (j : ℂ)).im)/2)) ∧
    Tendsto (fun r : ℝ => (boundaryTrace Θ r).im) (𝓝[>] j)
      (𝓝 ((K (j : ℂ)).im/2)) := by
  have hKi : Tendsto (fun r : ℝ => (K (r : ℂ)).im) (𝓝 j) (𝓝 (K (j : ℂ)).im) := by
    simpa only [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp
      (hK.continuousAt.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto)
  have hf := logarithmic_boundary_phase_formula hK he
  constructor
  · have hh : Tendsto (fun r : ℝ => ((k : ℝ)*Real.pi+(K (r : ℂ)).im)/2)
        (𝓝[<] j) (𝓝 (((k : ℝ)*Real.pi+(K (j : ℂ)).im)/2)) :=
      ((hKi.mono_left nhdsWithin_le_nhds).const_add ((k : ℝ)*Real.pi)).div_const 2
    apply hh.congr'
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hlt
    change r < j at hlt
    have hh := hr (ne_of_lt hlt)
    rw [if_pos hlt] at hh
    linear_combination -hh/2
  · have hh : Tendsto (fun r : ℝ => (K (r : ℂ)).im/2)
        (𝓝[>] j) (𝓝 ((K (j : ℂ)).im/2)) :=
      (hKi.mono_left nhdsWithin_le_nhds).div_const 2
    apply hh.congr'
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hgt
    change j < r at hgt
    have hh := hr (ne_of_gt hgt)
    rw [if_neg (not_lt.mpr (le_of_lt hgt)),zero_add] at hh
    linear_combination -hh/2

theorem logarithmic_phase_gap_jump {Θ K : ℂ → ℂ} {j α β : ℝ} {k : ℤ}
    (hK : AnalyticAt ℂ K (j : ℂ))
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ), 2*Θ w = (k : ℂ)*Complex.log (w-j)+K w)
    (hl : ∀ᶠ r : ℝ in 𝓝[<] j, (boundaryTrace Θ r).im = α)
    (hr : ∀ᶠ r : ℝ in 𝓝[>] j, (boundaryTrace Θ r).im = β) :
    α-β = (k : ℝ)*Real.pi/2 := by
  obtain ⟨hleft,hright⟩ := logarithmic_phase_one_sided_limits hK he
  have hα := tendsto_nhds_unique hleft (tendsto_const_nhds.congr' (hl.mono fun _ h => h.symm))
  have hβ := tendsto_nhds_unique hright (tendsto_const_nhds.congr' (hr.mono fun _ h => h.symm))
  linear_combination -hα+hβ

#print axioms logarithmic_phase_gap_jump

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
