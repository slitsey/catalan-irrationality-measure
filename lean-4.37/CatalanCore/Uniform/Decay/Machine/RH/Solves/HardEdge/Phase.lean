module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Coordinate

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology MeasureTheory Set Metric
open SimpleEnd (segmentPoint segmentPoint_mem_ball)

/-- Substitution t=squared radial distance removes the inverse square root in the hard-edge primitive. -/
def kernel (b : ℂ → ℂ) (e z : ℂ) (t : ℝ) : ℂ := 4 * b (segmentPoint e z t)
def kernelDeriv (b : ℂ → ℂ) (e z : ℂ) (t : ℝ) : ℂ :=
  4 * (t : ℂ) ^ 2 * deriv b (segmentPoint e z t)
def primitiveCoefficient (b : ℂ → ℂ) (e z : ℂ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) 1, kernel b e z t

theorem kernel_hasDerivAt {b : ℂ → ℂ} {e z : ℂ} {r t : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) (hz : z ∈ ball e r) (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun w => kernel b e w t) (kernelDeriv b e z t) z := by
  have hi : HasDerivAt (fun w : ℂ => segmentPoint e w t) ((t : ℂ) ^ 2) z := by
    simpa [segmentPoint, add_comm] using
      ((((hasDerivAt_id z).sub_const e).const_mul ((t : ℂ) ^ 2)).add_const e)
  have hh := ((hb _ (segmentPoint_mem_ball hz ht)).differentiableAt.hasDerivAt.comp z hi).const_mul 4
  convert hh using 1 <;> try funext w
  all_goals dsimp [kernel, kernelDeriv, Function.comp_def]
  all_goals ring

theorem kernel_continuousOn {b : ℂ → ℂ} {e : ℂ} {r : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) :
    ContinuousOn (fun p : ℂ × ℝ => kernel b e p.1 p.2) (ball e r ×ˢ Icc 0 1) := by
  have hm : MapsTo (fun p : ℂ × ℝ => segmentPoint e p.1 p.2)
      (ball e r ×ˢ Icc 0 1) (ball e r) := fun p hp => segmentPoint_mem_ball hp.1 hp.2
  have hc : Continuous (fun p : ℂ × ℝ => segmentPoint e p.1 p.2) := by
    unfold segmentPoint
    fun_prop
  exact (hb.continuousOn.comp hc.continuousOn hm).const_mul 4

theorem kernelDeriv_continuousOn {b : ℂ → ℂ} {e : ℂ} {r : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) :
    ContinuousOn (fun p : ℂ × ℝ => kernelDeriv b e p.1 p.2) (ball e r ×ˢ Icc 0 1) := by
  have hm : MapsTo (fun p : ℂ × ℝ => segmentPoint e p.1 p.2)
      (ball e r ×ˢ Icc 0 1) (ball e r) := fun p hp => segmentPoint_mem_ball hp.1 hp.2
  have hc : Continuous (fun p : ℂ × ℝ => segmentPoint e p.1 p.2) := by
    unfold segmentPoint
    fun_prop
  exact (by fun_prop : ContinuousOn (fun p : ℂ × ℝ => 4 * (p.2 : ℂ) ^ 2)
    (ball e r ×ˢ Icc 0 1)).mul (hb.deriv.continuousOn.comp hc.continuousOn hm)

theorem primitiveCoefficient_hasDerivAt {b : ℂ → ℂ} {e z : ℂ} {r : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) (hz : z ∈ ball e r) :
    HasDerivAt (primitiveCoefficient b e)
      (∫ t in Ioc (0 : ℝ) 1, kernelDeriv b e z t) z := by
  have hfd : ∀ p ∈ ball e r ×ˢ Icc (0 : ℝ) 1,
      fderiv ℂ (fun w => kernel b e w p.2) p.1 =
        ContinuousLinearMap.toSpanSingleton ℂ (kernelDeriv b e p.1 p.2) := by
    intro p hp
    exact (kernel_hasDerivAt hb hp.1 hp.2).hasFDerivAt.fderiv
  have hcont : ContinuousOn (fun p : ℂ × ℝ => fderiv ℂ (fun w => kernel b e w p.2) p.1)
      (ball e r ×ˢ Icc 0 1) := by
    apply ((ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).continuous.comp_continuousOn
      (kernelDeriv_continuousOn hb)).congr
    intro p hp
    exact hfd p hp
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (isOpen_ball.mem_nhds hz)
    isCompact_Icc measurableSet_Ioc (by simp) Ioc_subset_Icc_self (kernel_continuousOn hb)
    (fun t ht w hw => (kernel_hasDerivAt hb hw ht).differentiableAt.differentiableWithinAt) hcont
  have hct : ContinuousOn (fun t : ℝ => fderiv ℂ (fun w => kernel b e w t) z) (Icc 0 1) :=
    hcont.comp (by fun_prop : ContinuousOn (fun t : ℝ => (z, t)) (Icc (0 : ℝ) 1))
      (fun t ht => ⟨hz, ht⟩)
  have hi : IntegrableOn (fun t : ℝ => fderiv ℂ (fun w => kernel b e w t) z) (Ioc 0 1) :=
    hct.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh := h.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hi] at hh
  have hv : (∫ t in Ioc (0 : ℝ) 1, (fderiv ℂ (fun w => kernel b e w t) z) 1) =
      ∫ t in Ioc (0 : ℝ) 1, kernelDeriv b e z t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hfd (z, t) ⟨hz, Ioc_subset_Icc_self ht⟩]
    simp
  change HasDerivAt (fun x : ℂ => ∫ t in Ioc (0 : ℝ) 1, kernel b e x t) _ z
  exact hh.congr_deriv hv
theorem primitiveCoefficient_analyticAt {b : ℂ → ℂ} {e : ℂ} (hb : AnalyticAt ℂ b e) :
    AnalyticAt ℂ (primitiveCoefficient b e) e := by
  obtain ⟨r, hr, hball⟩ := hb.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ (primitiveCoefficient b e) (ball e r) :=
    fun z hz => (primitiveCoefficient_hasDerivAt hball hz).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))

theorem primitiveCoefficient_center (b : ℂ → ℂ) (e : ℂ) :
    primitiveCoefficient b e e = 4 * b e := by
  simp [primitiveCoefficient, kernel, segmentPoint]

theorem primitiveCoefficient_euler {b : ℂ → ℂ} {e z : ℂ} {r : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) (hz : z ∈ ball e r) :
    (z - e) * deriv (primitiveCoefficient b e) z +
      (1 / 2 : ℂ) * primitiveCoefficient b e z = 2 * b z := by
  let Q : ℝ → ℂ := fun t => 4 * (t : ℂ) * b (segmentPoint e z t)
  let Q' : ℝ → ℂ := fun t => kernel b e z t + 2 * (z - e) * kernelDeriv b e z t
  have hQ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Q (Q' t) t := by
    intro t ht
    have ho : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id' (t : ℂ)).comp_ofReal
    have hi : HasDerivAt (fun t : ℝ => segmentPoint e z t) (2 * (t : ℂ) * (z - e)) t := by
      convert ((ho.pow 2).mul_const (z - e)).add_const e using 1 <;> try funext w
      all_goals dsimp [segmentPoint]
      all_goals ring
    have hc := (hb _ (segmentPoint_mem_ball hz ht)).differentiableAt.hasDerivAt.scomp t hi
    have hh := (ho.const_mul 4).mul hc
    convert hh using 1 <;> try funext w
    all_goals dsimp [Q, Q', kernel, kernelDeriv, Function.comp_def, Pi.mul_def]
    all_goals ring
  have hk : ContinuousOn (kernel b e z) (Icc (0 : ℝ) 1) :=
    (kernel_continuousOn hb).comp
      (by fun_prop : ContinuousOn (fun t : ℝ => (z, t)) (Icc (0 : ℝ) 1)) (fun t ht => ⟨hz, ht⟩)
  have hd : ContinuousOn (kernelDeriv b e z) (Icc (0 : ℝ) 1) :=
    (kernelDeriv_continuousOn hb).comp
      (by fun_prop : ContinuousOn (fun t : ℝ => (z, t)) (Icc (0 : ℝ) 1)) (fun t ht => ⟨hz, ht⟩)
  have hQcont : ContinuousOn Q' (uIcc (0 : ℝ) 1) := by
    simpa [Q', Pi.add_def, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hk.add (hd.const_mul (2 * (z - e)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hQ t (by simpa using ht)) hQcont.intervalIntegrable
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hFTC
  have hki : IntegrableOn (kernel b e z) (Ioc (0 : ℝ) 1) := hk.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdi : IntegrableOn (kernelDeriv b e z) (Ioc (0 : ℝ) 1) := hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsum : (∫ t in Ioc (0 : ℝ) 1, Q' t) =
      primitiveCoefficient b e z + 2 * (z - e) * ∫ t in Ioc (0 : ℝ) 1, kernelDeriv b e z t := by
    dsimp only [Q']
    rw [integral_add hki (hdi.const_mul _), integral_const_mul]
    rfl
  rw [hsum] at hFTC
  have hQend : Q 1 - Q 0 = 4 * b z := by simp [Q, segmentPoint]
  rw [hQend] at hFTC
  rw [(primitiveCoefficient_hasDerivAt hb hz).deriv]
  linear_combination (1 / 2 : ℂ) * hFTC

theorem primitiveCoefficient_ne {b : ℂ → ℂ} {e : ℂ} (hb : b e ≠ 0) :
    primitiveCoefficient b e e ≠ 0 := by
  rw [primitiveCoefficient_center]
  exact mul_ne_zero (by norm_num) hb
/-- Squaring the hard-edge primitive gives a conformal coordinate. -/
theorem analytic_square_coordinate {h : ℂ → ℂ} {e : ℂ}
    (hh : AnalyticAt ℂ h e) (hh0 : h e ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      ∀ z, 16 * f z = (z - e) * h z ^ 2 := by
  let f : ℂ → ℂ := fun z => (z - e) * h z ^ 2 / 16
  have hf : AnalyticAt ℂ f e := by
    dsimp [f]
    fun_prop
  have hd : deriv f e = h e ^ 2 / 16 := by
    have H := (((hasDerivAt_id e).sub_const e).mul (hh.differentiableAt.hasDerivAt.pow 2)).div_const 16
    convert H.deriv using 1 <;> simp [f]
  refine ⟨f, hf, by simp [f], hd ▸ div_ne_zero (pow_ne_zero _ hh0) (by norm_num), ?_⟩
  intro z
  dsimp [f]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge







