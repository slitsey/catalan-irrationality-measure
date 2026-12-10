module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.DensityTransform

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

noncomputable def betaKernel (B q : ℕ) (u s : ℝ) : ℝ :=
  s ^ B * (1 - s) ^ (q + 1) / (1 - u * s)

theorem betaKernel_bounds (B q : ℕ) {u s : ℝ} (hu : u ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ betaKernel B q u s ∧ betaKernel B q u s ≤ 1 := by
  by_cases hs1 : s = 1
  · subst s
    simp [betaKernel]
  have hslt : s < 1 := lt_of_le_of_ne hs.2 hs1
  have hs0 : 0 ≤ s := hs.1
  have hs01 : s ≤ 1 := hs.2
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have h1s1 : 1 - s ≤ 1 := by linarith
  have hm : u * s ≤ s := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu hs.1
  have hd : 0 < 1 - u * s := by linarith
  have hp : 0 ≤ s ^ B * (1 - s) ^ q := mul_nonneg (pow_nonneg hs0 _) (pow_nonneg h1s _)
  have hb : s ^ B * (1 - s) ^ q ≤ 1 := by
    calc
      _ ≤ 1 * (1 - s) ^ q := mul_le_mul_of_nonneg_right (pow_le_one₀ hs0 hs01) (pow_nonneg h1s _)
      _ ≤ 1 := by simpa only [one_mul] using pow_le_one₀ h1s h1s1 (n := q)
  constructor
  · unfold betaKernel
    exact div_nonneg (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg h1s _)) hd.le
  · apply le_trans _ hb
    unfold betaKernel
    apply (div_le_iff₀ hd).mpr
    rw [pow_succ]
    have hh := mul_le_mul_of_nonneg_left (show 1 - s ≤ 1 - u * s by linarith) hp
    simpa only [mul_assoc] using hh

theorem integrable_betaKernel (B q : ℕ) {u : ℝ} (hu : u ≤ 1) :
    Integrable (betaKernel B q u) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hm : Measurable (betaKernel B q u) := by
    unfold betaKernel
    fun_prop
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hb := betaKernel_bounds B q hu hs
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

theorem norm_integral_betaKernel_le_one (B q : ℕ) {u : ℝ} (hu : u ≤ 1) :
    ‖∫ s in (0 : ℝ)..1, betaKernel B q u s‖ ≤ 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have hh : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖betaKernel B q u s‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hb := betaKernel_bounds B q hu hs
    simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  have hn := norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) hh
  simpa using hn

#print axioms norm_integral_betaKernel_le_one

end CatalanCore.Uniform.Decay.Machine.RH.Beta
