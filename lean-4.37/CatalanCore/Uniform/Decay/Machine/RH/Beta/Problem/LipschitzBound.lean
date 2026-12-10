module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.LipschitzCauchy
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.JumpLog

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Metric

theorem cauchy_interval_lipschitz_bound {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    {L : NNReal} (hf : LipschitzOnWith L f (Icc a b)) (ha : f a = 0) (hb : f b = 0)
    (R : ℝ) : ∃ B : ℝ, ∀ z : ℂ, z.im ≠ 0 → ‖(a : ℂ) - z‖ ≤ R → ‖(b : ℂ) - z‖ ≤ R →
      ‖∫ s in Icc a b, f s * ((s : ℂ) - z)⁻¹‖ ≤ B := by
  let Q : ℂ → ℝ := fun w => |‖w‖ * Real.log ‖w‖| + ‖w‖ * Real.pi
  have hQ : Continuous Q :=
    (Real.continuous_mul_log.comp continuous_norm).abs.add (continuous_norm.mul continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hQ.continuousOn
  have hQM (w : ℂ) (hw : ‖w‖ ≤ R) : Q w ≤ M := by
    have hh := hM w (by simpa only [mem_closedBall, dist_zero_right] using hw)
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hh)
  refine ⟨(L : ℝ) * volume.real (Icc a b) + 2 * (L : ℝ) * M, ?_⟩
  intro z hz hza hzb
  let x : ℝ := realClamp a b z.re
  let K : ℝ → ℂ := fun s => ((s : ℂ) - z)⁻¹
  have hK : Continuous K := (Complex.continuous_ofReal.sub continuous_const).inv₀ (real_sub_ne_zero hz)
  have hI : IntegrableOn K (Icc a b) := hK.continuousOn.integrableOn_Icc
  have hRem : IntegrableOn (fun s => (f s - f x) * K s) (Icc a b) :=
    ((hf.continuousOn.sub continuousOn_const).mul hK.continuousOn).integrableOn_Icc
  have hEq : (∫ s in Icc a b, f s * K s) =
      (∫ s in Icc a b, (f s - f x) * K s) + f x * (∫ s in Icc a b, K s) := by
    have heq : (fun s => f s * K s) = fun s => (f s - f x) * K s + f x * K s := by funext s; ring
    rw [heq, integral_add hRem (hI.const_mul _), integral_const_mul]
  have hKernel : (∫ s in Icc a b, K s) = Complex.log ((b : ℂ) - z) - Complex.log ((a : ℂ) - z) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact integral_real_sub_inv a b hz
  have hRemBound : ‖∫ s in Icc a b, (f s - f x) * K s‖ ≤ (L : ℝ) * volume.real (Icc a b) :=
    norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      (fun s hs => norm_cauchy_remainder_le hab hf hz hs)
  have hLogA : ‖f x * Complex.log ((a : ℂ) - z)‖ ≤ (L : ℝ) * M :=
    (norm_cauchy_endpoint_log_le hab hf ⟨le_rfl, hab⟩ ha z).trans
      (mul_le_mul_of_nonneg_left (hQM _ hza) L.coe_nonneg)
  have hLogB : ‖f x * Complex.log ((b : ℂ) - z)‖ ≤ (L : ℝ) * M :=
    (norm_cauchy_endpoint_log_le hab hf ⟨hab, le_rfl⟩ hb z).trans
      (mul_le_mul_of_nonneg_left (hQM _ hzb) L.coe_nonneg)
  change ‖∫ s in Icc a b, f s * K s‖ ≤ _
  rw [hEq, hKernel, mul_sub]
  calc
    _ ≤ ‖∫ s in Icc a b, (f s - f x) * K s‖ +
        ‖f x * Complex.log ((b : ℂ) - z) - f x * Complex.log ((a : ℂ) - z)‖ := norm_add_le _ _
    _ ≤ (L : ℝ) * volume.real (Icc a b) +
        (‖f x * Complex.log ((b : ℂ) - z)‖ + ‖f x * Complex.log ((a : ℂ) - z)‖) :=
      add_le_add hRemBound (norm_sub_le _ _)
    _ ≤ (L : ℝ) * volume.real (Icc a b) + ((L : ℝ) * M + (L : ℝ) * M) :=
      add_le_add le_rfl (add_le_add hLogB hLogA)
    _ = _ := by ring

#print axioms cauchy_interval_lipschitz_bound

end CatalanCore.Uniform.Decay.Machine.RH.Beta
