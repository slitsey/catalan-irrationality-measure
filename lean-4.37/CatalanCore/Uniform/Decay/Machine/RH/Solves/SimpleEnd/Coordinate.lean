module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology MeasureTheory Set Metric

def segmentPoint (e z : ℂ) (t : ℝ) : ℂ := e + (t : ℂ) ^ 2 * (z - e)
def primitiveKernel (b : ℂ → ℂ) (e z : ℂ) (t : ℝ) : ℂ :=
  4 * (t : ℂ) ^ 2 * b (segmentPoint e z t)
def primitiveKernelDeriv (b : ℂ → ℂ) (e z : ℂ) (t : ℝ) : ℂ :=
  4 * (t : ℂ) ^ 4 * deriv b (segmentPoint e z t)
def primitiveCoefficient (b : ℂ → ℂ) (e z : ℂ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) 1, primitiveKernel b e z t

theorem segmentPoint_mem_ball {e z : ℂ} {r t : ℝ}
    (hz : z ∈ ball e r) (ht : t ∈ Icc 0 1) : segmentPoint e z t ∈ ball e r := by
  rw [mem_ball, dist_eq_norm] at hz ⊢
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  calc ‖segmentPoint e z t - e‖ = t ^ 2 * ‖z - e‖ := by
         simp [segmentPoint, norm_mul, norm_pow, Real.norm_of_nonneg ht.1]
       _ ≤ ‖z - e‖ := mul_le_of_le_one_left (norm_nonneg _) ht2
       _ < r := hz

theorem primitiveKernel_hasDerivAt {b : ℂ → ℂ} {e z : ℂ} {r t : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) (hz : z ∈ ball e r) (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun w => primitiveKernel b e w t) (primitiveKernelDeriv b e z t) z := by
  have hi : HasDerivAt (fun w : ℂ => segmentPoint e w t) ((t : ℂ) ^ 2) z := by
    simpa [segmentPoint, add_comm] using
      ((((hasDerivAt_id z).sub_const e).const_mul ((t : ℂ) ^ 2)).add_const e)
  have hh := ((hb _ (segmentPoint_mem_ball hz ht)).differentiableAt.hasDerivAt.comp z hi).const_mul
    (4 * (t : ℂ) ^ 2)
  convert hh using 1 <;> dsimp [primitiveKernel, primitiveKernelDeriv] <;> ring

theorem primitiveKernel_continuousOn {b : ℂ → ℂ} {e : ℂ} {r : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) :
    ContinuousOn (fun p : ℂ × ℝ => primitiveKernel b e p.1 p.2) (ball e r ×ˢ Icc 0 1) := by
  have hm : MapsTo (fun p : ℂ × ℝ => segmentPoint e p.1 p.2)
      (ball e r ×ˢ Icc 0 1) (ball e r) := fun p hp => segmentPoint_mem_ball hp.1 hp.2
  have hc : Continuous (fun p : ℂ × ℝ => segmentPoint e p.1 p.2) := by
    unfold segmentPoint
    fun_prop
  exact (by fun_prop : ContinuousOn (fun p : ℂ × ℝ => 4 * (p.2 : ℂ) ^ 2)
    (ball e r ×ˢ Icc 0 1)).mul (hb.continuousOn.comp hc.continuousOn hm)

theorem primitiveKernelDeriv_continuousOn {b : ℂ → ℂ} {e : ℂ} {r : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) :
    ContinuousOn (fun p : ℂ × ℝ => primitiveKernelDeriv b e p.1 p.2)
      (ball e r ×ˢ Icc 0 1) := by
  have hm : MapsTo (fun p : ℂ × ℝ => segmentPoint e p.1 p.2)
      (ball e r ×ˢ Icc 0 1) (ball e r) := fun p hp => segmentPoint_mem_ball hp.1 hp.2
  have hc : Continuous (fun p : ℂ × ℝ => segmentPoint e p.1 p.2) := by
    unfold segmentPoint
    fun_prop
  exact (by fun_prop : ContinuousOn (fun p : ℂ × ℝ => 4 * (p.2 : ℂ) ^ 4)
    (ball e r ×ˢ Icc 0 1)).mul (hb.deriv.continuousOn.comp hc.continuousOn hm)

set_option maxHeartbeats 800000 in
theorem primitiveCoefficient_hasDerivAt {b : ℂ → ℂ} {e z : ℂ} {r : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) (hz : z ∈ ball e r) :
    HasDerivAt (primitiveCoefficient b e)
      (∫ t in Ioc (0 : ℝ) 1, primitiveKernelDeriv b e z t) z := by
  have hfd : ∀ p ∈ ball e r ×ˢ Icc (0 : ℝ) 1,
      fderiv ℂ (fun w => primitiveKernel b e w p.2) p.1 =
        ContinuousLinearMap.toSpanSingleton ℂ (primitiveKernelDeriv b e p.1 p.2) := by
    intro p hp
    exact (primitiveKernel_hasDerivAt hb hp.1 hp.2).hasFDerivAt.fderiv
  have hcont : ContinuousOn
      (fun p : ℂ × ℝ => fderiv ℂ (fun w => primitiveKernel b e w p.2) p.1)
      (ball e r ×ˢ Icc 0 1) := by
    apply ((ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).continuous.comp_continuousOn
      (primitiveKernelDeriv_continuousOn hb)).congr
    intro p hp
    exact hfd p hp
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (isOpen_ball.mem_nhds hz)
    isCompact_Icc measurableSet_Ioc (by simp) Ioc_subset_Icc_self
    (primitiveKernel_continuousOn hb)
    (fun t ht w hw => (primitiveKernel_hasDerivAt hb hw ht).differentiableAt.differentiableWithinAt)
    hcont
  have hct : ContinuousOn
      (fun t : ℝ => fderiv ℂ (fun w => primitiveKernel b e w t) z) (Icc 0 1) :=
    hcont.comp (by fun_prop : ContinuousOn (fun t : ℝ => (z, t)) (Icc (0 : ℝ) 1))
      (fun t ht => ⟨hz, ht⟩)
  have hi : IntegrableOn
      (fun t : ℝ => fderiv ℂ (fun w => primitiveKernel b e w t) z) (Ioc 0 1) :=
    hct.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh := h.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hi] at hh
  have hv : (∫ t in Ioc (0 : ℝ) 1, (fderiv ℂ (fun w => primitiveKernel b e w t) z) 1) =
      ∫ t in Ioc (0 : ℝ) 1, primitiveKernelDeriv b e z t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hfd (z, t) ⟨hz, Ioc_subset_Icc_self ht⟩]
    simp
  change HasDerivAt (fun x : ℂ => ∫ t in Ioc (0 : ℝ) 1, primitiveKernel b e x t) _ z
  exact hh.congr_deriv hv

theorem primitiveCoefficient_analyticAt {b : ℂ → ℂ} {e : ℂ} (hb : AnalyticAt ℂ b e) :
    AnalyticAt ℂ (primitiveCoefficient b e) e := by
  obtain ⟨r, hr, hball⟩ := hb.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ (primitiveCoefficient b e) (ball e r) :=
    fun z hz => (primitiveCoefficient_hasDerivAt hball hz).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
