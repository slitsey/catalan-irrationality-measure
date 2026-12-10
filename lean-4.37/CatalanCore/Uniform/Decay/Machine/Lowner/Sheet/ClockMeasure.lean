module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Clock
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Particle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex

/-- Cauchy transform of the actual constant-clock arc measure. -/
theorem arcCharge_cauchy {γ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hm : AEMeasurable γ (volume.restrict (Icc (0 : ℝ) T))) (z : ℂ) :
    cauchyTransform (arcCharge γ T) z =
      (1 / Real.pi : ℝ) • (∫ t in (0 : ℝ)..T, (z - γ t)⁻¹) := by
  unfold cauchyTransform arcCharge
  have hk : Measurable (fun s : ℂ => (z - s)⁻¹) := (measurable_const.sub measurable_id).inv
  rw [integral_smul_measure, integral_map hm hk.aestronglyMeasurable]
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]

namespace ClockedLift
variable {L : AnalyticLeg} {ξ η : ℝ} {W : ℂ → ℂ} (C : ClockedLift L ξ η W)

/-- Monotone clock substitution works even at a stationary endpoint. -/
theorem clock_substitution (f : ℝ → ℂ) :
    (∫ t in (0 : ℝ)..1, (C.p (t : ℂ)).re • f (C.clock t)) =
      ∫ u in (0 : ℝ)..C.clock 1, f u := by
  have hc : ContinuousOn C.clock (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => (C.clock_deriv t ht).continuousAt.continuousWithinAt
  have hh := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := f) hc
    (fun t ht => C.clock_deriv t (Ioo_subset_Icc_self (by simpa using ht)))
    (fun t ht => C.p_nonneg t (Ioo_subset_Icc_self (by simpa using ht)))
  simpa only [Function.comp_apply, C.clock_zero] using hh

/-- The analytic leg density is the actual dt/pi charge under the Im-W clock. -/
theorem transform_eq_arcCharge {γ : ℝ → ℂ}
    (hm : AEMeasurable γ (volume.restrict (Icc (0 : ℝ) (C.clock 1))))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ (C.clock t) = L.γ (t : ℂ)) (z : ℂ) :
    legTransform L (fun τ => C.p τ / (Real.pi : ℂ)) z =
      cauchyTransform (arcCharge γ (C.clock 1)) z := by
  have hT : 0 ≤ C.clock 1 := by
    have hh := C.clock_strictMono.monotoneOn (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) zero_le_one
    simpa only [C.clock_zero] using hh
  rw [arcCharge_cauchy hT hm]
  have he := C.clock_substitution (fun u => (z - γ u)⁻¹)
  rw [← he]
  unfold legTransform kern
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [hγ t ht]
  have hp : (((C.p (t : ℂ)).re : ℝ) : ℂ) = C.p (t : ℂ) := by
    apply Complex.ext <;> simp [C.p_real t ht]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, hp, div_eq_mul_inv, Complex.ofReal_inv]
  push_cast
  ring

end ClockedLift
end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ClockedLift.transform_eq_arcCharge
