module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Residue
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.LogPrimitive
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.PhaseGrowth.Near

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem logarithmic_phase_coordinate_bound (d : Data) (hη : 0 < d.η)
    {Θ K : ℂ → ℂ} {j : ℝ} {k : ℤ} (hj : j ≠ 0)
    (hK : AnalyticAt ℂ K (j : ℂ))
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ), 2*Θ w = (k : ℂ)*Complex.log (w-j)+K w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝[upper] (j : ℂ),
      ‖Θ w‖ ≤ C*(1+|Real.log ‖d.z w-d.z (j : ℂ)‖|) := by
  have hf0 : projectionFactor d j (j : ℂ) ≠ 0 := by
    have hr : 0 < d.η/2*(1+(j*j)⁻¹) := mul_pos (half_pos hη)
      (by have hp := inv_nonneg.mpr (mul_self_nonneg j); linarith)
    have hh : projectionFactor d j (j : ℂ) = ((d.η/2*(1+(j*j)⁻¹) : ℝ) : ℂ) := by
      simp [projectionFactor]
    rw [hh]
    exact Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog : ContinuousAt (fun w => |Real.log ‖projectionFactor d j w‖|) (j : ℂ) :=
    ((projectionFactor_continuousAt d hj).norm.log (norm_ne_zero_iff.mpr hf0)).abs
  let D := |Real.log ‖projectionFactor d j (j : ℂ)‖|+1
  let M := ‖K (j : ℂ)‖+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf := (projectionFactor_continuousAt d hj).eventually_ne hf0
  have hd : ∀ᶠ w in 𝓝 (j : ℂ), |Real.log ‖projectionFactor d j w‖| ≤ D :=
    (hlog.eventually (Iio_mem_nhds (by dsimp [D]; linarith))).mono (fun _ hh => hh.le)
  have hm : ∀ᶠ w in 𝓝 (j : ℂ), ‖K w‖ ≤ M :=
    (hK.continuousAt.norm.eventually (Iio_mem_nhds (by dsimp [M]; linarith))).mono (fun _ hh => hh.le)
  refine ⟨‖(k : ℂ)‖*(D+Real.pi+1)+M,by positivity,?_⟩
  filter_upwards [he,hf.filter_mono nhdsWithin_le_nhds,hd.filter_mono nhdsWithin_le_nhds,
    hm.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hfw hdw hmw hwu
  have hwj : w-(j : ℂ) ≠ 0 := by
    intro hh
    have hi := congrArg Complex.im hh
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hi
    exact (show 0 < w.im from hwu).ne' hi
  have hfac := congrArg norm (projection_difference_factor d hj (upper_ne_zero hwu))
  rw [norm_mul] at hfac
  have hlogs : Real.log ‖w-(j : ℂ)‖ =
      Real.log ‖d.z w-d.z (j : ℂ)‖-Real.log ‖projectionFactor d j w‖ := by
    rw [hfac,Real.log_mul (norm_ne_zero_iff.mpr hwj) (norm_ne_zero_iff.mpr hfw)]
    ring
  have hlogb : ‖Complex.log (w-j)‖ ≤ |Real.log ‖d.z w-d.z (j : ℂ)‖|+D+Real.pi := by
    have hh := Trace.norm_log_le_abs_log_norm_add_pi (w-j)
    rw [hlogs] at hh
    have ht := abs_sub (Real.log ‖d.z w-d.z (j : ℂ)‖) (Real.log ‖projectionFactor d j w‖)
    exact hh.trans (by linarith)
  have hn := congrArg norm hw
  rw [norm_mul] at hn
  have hb := norm_add_le ((k : ℂ)*Complex.log (w-j)) (K w)
  rw [norm_mul] at hb
  have hk := norm_nonneg (k : ℂ)
  have ha := abs_nonneg (Real.log ‖d.z w-d.z (j : ℂ)‖)
  norm_num at hn
  have hcoef : ‖(k : ℂ)‖ ≤ ‖(k : ℂ)‖*(D+Real.pi+1)+M := by
    nlinarith [mul_nonneg hk (add_nonneg hD Real.pi_pos.le)]
  have hmul := mul_le_mul_of_nonneg_right hcoef ha
  nlinarith [mul_le_mul_of_nonneg_left hlogb hk,norm_nonneg (Θ w)]

#print axioms logarithmic_phase_coordinate_bound

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
