module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Quarter

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology

/-- A marked logarithm with a known finite limit continues analytically in the
square-root coordinate whenever its exponential does. -/
theorem quarter_log_extension {F G : ℂ → ℂ} {v : ℂ}
    (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = Complex.exp v)
    (hF : Tendsto F (𝓝[quarter] (0 : ℂ)) (𝓝 v))
    (he : ∀ᶠ u in 𝓝[quarter] (0 : ℂ), Complex.exp (F u) = G u) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ K 0 = v ∧ K =ᶠ[𝓝[quarter] (0 : ℂ)] F := by
  let K : ℂ → ℂ := fun u => v+Complex.log (G u/Complex.exp v)
  have hunit : G 0/Complex.exp v = 1 := by rw [hG0,div_self (Complex.exp_ne_zero _)]
  have hK : AnalyticAt ℂ K 0 := by
    apply analyticAt_const.add
    apply (hG.div analyticAt_const (Complex.exp_ne_zero _)).clog
    change G 0/Complex.exp v ∈ slitPlane
    rw [hunit]
    simp [Complex.mem_slitPlane_iff]
  have hK0 : K 0 = v := by simp only [K,hunit,Complex.log_one,add_zero]
  have hIm : Tendsto (fun u => (F u-v).im) (𝓝[quarter] (0 : ℂ)) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self,Complex.zero_im,Function.comp_def] using
      Complex.continuous_im.continuousAt.tendsto.comp (hF.sub_const v)
  have hb := hIm.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  refine ⟨K,hK,hK0,?_⟩
  filter_upwards [he,hb] with u heu hub
  change v+Complex.log (G u/Complex.exp v) = F u
  rw [← heu,← Complex.exp_sub,Complex.log_exp hub.1 hub.2.le]
  ring

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
