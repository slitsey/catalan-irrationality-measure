module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set
open scoped Interval

/-- The inner beta moment is measurable in its parameter. -/
theorem measurable_inner_moment (b q : ℕ) :
    Measurable (fun t : ℝ => ∫ s in (0 : ℝ)..1, s ^ b * (1 - s) ^ q / (1 - t * s)) := by
  have hf : StronglyMeasurable (fun p : ℝ × ℝ => p.2 ^ b * (1 - p.2) ^ q / (1 - p.1 * p.2)) := by
    fun_prop
  have hh := hf.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hh.measurable

/-- The zero at the endpoint controls the Cauchy kernel uniformly. -/
theorem inner_moment_bound (b q h : ℕ) (hh : 1 ≤ h) (t : ℝ)
    (ht : -1 ≤ t) (ht1 : t ≤ 1) :
    ‖(1 - t) ^ h * (∫ s in (0 : ℝ)..1, s ^ b * (1 - s) ^ q / (1 - t * s))‖ ≤
      (2 : ℝ) ^ h := by
  by_cases he : t = 1
  · subst t
    simp [show h ≠ 0 by omega]
  have htlt : t < 1 := lt_of_le_of_ne ht1 he
  rw [← intervalIntegral.integral_const_mul]
  have hbound : ∀ s ∈ Ι (0 : ℝ) 1,
      ‖(1 - t) ^ h * (s ^ b * (1 - s) ^ q / (1 - t * s))‖ ≤ (2 : ℝ) ^ h := by
    intro s hs
    have hs' : s ∈ Ioc (0 : ℝ) 1 := by simpa using hs
    have hs0 : 0 ≤ s := hs'.1.le
    have hs1 : s ≤ 1 := hs'.2
    have hts : t * s < 1 := by
      by_cases ht0 : 0 ≤ t
      · exact (mul_le_mul_of_nonneg_left hs1 ht0).trans_lt (by simpa using htlt)
      · have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht0) hs0
        linarith
    have hden : 0 < 1 - t * s := by linarith
    have hw0 : 0 ≤ s ^ b * (1 - s) ^ q := by positivity
    have hw1 : s ^ b * (1 - s) ^ q ≤ 1 := by
      have hb : s ^ b ≤ 1 := pow_le_one₀ hs0 hs1
      have hq : (1 - s) ^ q ≤ 1 := pow_le_one₀ (by linarith : 0 ≤ 1 - s) (by linarith : 1 - s ≤ 1)
      nlinarith [pow_nonneg hs0 b, pow_nonneg (by linarith : 0 ≤ 1 - s) q]
    have hp0 : 0 ≤ (1 - t) ^ h := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases ht0 : t ≤ 0
    · have hden1 : 1 ≤ 1 - t * s := by nlinarith
      have hp2 : (1 - t) ^ h ≤ (2 : ℝ) ^ h := pow_le_pow_left₀ (by linarith) (by linarith) h
      calc
        (1 - t) ^ h * (s ^ b * (1 - s) ^ q / (1 - t * s)) ≤ (1 - t) ^ h * 1 := by
          apply mul_le_mul_of_nonneg_left _ hp0
          exact (div_le_one hden).mpr (hw1.trans hden1)
        _ ≤ _ := by simpa using hp2
    · have htpos : 0 < t := lt_of_not_ge ht0
      have hbase : (1 - t) ^ h ≤ 1 - t := by
        obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
        rw [pow_succ]
        have hp : (1 - t) ^ a ≤ 1 := pow_le_one₀ (by linarith : 0 ≤ 1 - t) (by linarith : 1 - t ≤ 1)
        nlinarith
      have hle : (1 - t) ^ h * (s ^ b * (1 - s) ^ q) ≤ 1 - t * s := by
        have hprod := mul_le_mul_of_nonneg_left hw1 hp0
        nlinarith
      calc
        (1 - t) ^ h * (s ^ b * (1 - s) ^ q / (1 - t * s)) ≤ 1 := by
          rw [← mul_div_assoc]
          exact (div_le_one hden).mpr hle
        _ ≤ _ := one_le_pow₀ (by norm_num)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hh

end CatalanCore.Uniform.Decay.Machine.RH.Beta


