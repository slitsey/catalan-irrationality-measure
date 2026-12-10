module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Coordinate

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology MeasureTheory Set Metric

theorem primitiveCoefficient_center (b : ℂ → ℂ) (e : ℂ) :
    primitiveCoefficient b e e = (4 / 3 : ℂ) * b e := by
  have hi : (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ 2) = (1 / 3 : ℂ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have he : (fun t : ℝ => (t : ℂ) ^ 2) = fun t => ((t ^ 2 : ℝ) : ℂ) := by
      ext t
      simp
    rw [he, intervalIntegral.integral_ofReal, integral_pow]
    norm_num
  simp only [primitiveCoefficient, primitiveKernel, segmentPoint, sub_self, mul_zero, add_zero]
  rw [integral_mul_const, integral_const_mul, hi]
  ring

set_option maxHeartbeats 800000 in
theorem primitiveCoefficient_euler {b : ℂ → ℂ} {e z : ℂ} {r : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) (hz : z ∈ ball e r) :
    (z - e) * deriv (primitiveCoefficient b e) z +
      (3 / 2 : ℂ) * primitiveCoefficient b e z = 2 * b z := by
  let Q : ℝ → ℂ := fun t => 4 * (t : ℂ) ^ 3 * b (segmentPoint e z t)
  let Q' : ℝ → ℂ := fun t => 3 * primitiveKernel b e z t +
    2 * (z - e) * primitiveKernelDeriv b e z t
  have hQ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Q (Q' t) t := by
    intro t ht
    have ho : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id' (t : ℂ)).comp_ofReal
    have hi : HasDerivAt (fun t : ℝ => segmentPoint e z t)
        (2 * (t : ℂ) * (z - e)) t := by
      convert ((ho.pow 2).mul_const (z - e)).add_const e using 1 <;>
        try funext w
      all_goals dsimp [segmentPoint]
      all_goals ring
    have hc := ((hb _ (segmentPoint_mem_ball hz ht)).differentiableAt.hasDerivAt.scomp t hi)
    have hh := ((ho.pow 3).const_mul 4).mul hc
    convert hh using 1 <;> try funext w
    all_goals dsimp [Q, Q', primitiveKernel, primitiveKernelDeriv]
    all_goals ring
  have hk : ContinuousOn (primitiveKernel b e z) (Icc (0 : ℝ) 1) :=
    (primitiveKernel_continuousOn hb).comp
      (by fun_prop : ContinuousOn (fun t : ℝ => (z, t)) (Icc (0 : ℝ) 1)) (fun t ht => ⟨hz, ht⟩)
  have hd : ContinuousOn (primitiveKernelDeriv b e z) (Icc (0 : ℝ) 1) :=
    (primitiveKernelDeriv_continuousOn hb).comp
      (by fun_prop : ContinuousOn (fun t : ℝ => (z, t)) (Icc (0 : ℝ) 1)) (fun t ht => ⟨hz, ht⟩)
  have hQcont : ContinuousOn Q' (uIcc (0 : ℝ) 1) := by
    simpa [Q', Pi.add_def, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      (hk.const_mul 3).add (hd.const_mul (2 * (z - e)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hQ t (by simpa using ht)) hQcont.intervalIntegrable
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hFTC
  have hki : IntegrableOn (primitiveKernel b e z) (Ioc (0 : ℝ) 1) :=
    hk.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdi : IntegrableOn (primitiveKernelDeriv b e z) (Ioc (0 : ℝ) 1) :=
    hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsum : (∫ t in Ioc (0 : ℝ) 1, Q' t) =
      3 * primitiveCoefficient b e z +
      2 * (z - e) * ∫ t in Ioc (0 : ℝ) 1, primitiveKernelDeriv b e z t := by
    dsimp only [Q']
    rw [integral_add (hki.const_mul _) (hdi.const_mul _), integral_const_mul, integral_const_mul]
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

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
