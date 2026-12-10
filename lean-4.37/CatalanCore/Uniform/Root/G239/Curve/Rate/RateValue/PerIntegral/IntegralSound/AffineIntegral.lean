module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory

theorem rate_midpoint_rounding (i : Fin 9) (C D : ℝ)
    (hC : rateCentreLower i ≤ C ∧ C ≤ rateCentreUpper i)
    (hD : rateDirectionLower i ≤ D ∧ D ≤ rateDirectionUpper i) :
    |C-rateCentreApprox i| ≤ 1/2000000000000 ∧
      |D-rateFirstApprox i| ≤ 1/2000000000000 := by
  fin_cases i
  all_goals
    norm_num [rateCentreLower,rateCentreUpper,rateDirectionLower,rateDirectionUpper,
      rateCentreApprox,rateFirstApprox,rateThresholds,rateUnitThresholds,
      Arithmetic.Representative.thresholds,Arithmetic.M2.thresholds,
      Arithmetic.H0.thresholds,Arithmetic.H1.thresholds,Arithmetic.H2.thresholds,
      Arithmetic.Z2.thresholds,Arithmetic.Z3.thresholds,Arithmetic.O2.thresholds,
      Arithmetic.O3.thresholds,abs_le] at hC hD ⊢
    constructor <;> constructor <;> linarith

theorem affine_integral_error (F C D : ℝ → ℝ) (σ B : ℝ)
    (hF : ContinuousOn F (Icc (0:ℝ) 1)) (hC : Continuous C) (hD : Continuous D)
    (he : ∀ s ∈ Icc (0:ℝ) 1, |F s-C s-σ*D s| ≤ B) :
    |(∫ s in (0:ℝ)..1, F s)-(∫ s in (0:ℝ)..1, C s)-σ*(∫ s in (0:ℝ)..1, D s)| ≤ B := by
  have hFi : IntervalIntegrable F volume 0 1 := hF.intervalIntegrable_of_Icc (by norm_num)
  have hCi : IntervalIntegrable C volume 0 1 := hC.intervalIntegrable (0:ℝ) 1
  have hDi : IntervalIntegrable D volume 0 1 := hD.intervalIntegrable (0:ℝ) 1
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (f:=fun s => F s-C s-σ*D s) (C:=B) (by
      intro s hs
      have hs' : s ∈ Icc (0:ℝ) 1 := by
        rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
        exact ⟨hs.1.le,hs.2⟩
      simpa only [Real.norm_eq_abs] using he s hs')
  rw [intervalIntegral.integral_sub (hFi.sub hCi) (hDi.const_mul σ),
    intervalIntegral.integral_sub hFi hCi,intervalIntegral.integral_const_mul] at hb
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,one_mul,mul_one] using hb

theorem rate_affine_integral_midpoint (i : Fin 9) (σ I C D B : ℝ)
    (hσ : |σ| ≤ 1) (hI : |I-C-σ*D| ≤ B)
    (hC : rateCentreLower i ≤ C ∧ C ≤ rateCentreUpper i)
    (hD : rateDirectionLower i ≤ D ∧ D ≤ rateDirectionUpper i) :
    |I-rateCentreApprox i-σ*rateFirstApprox i| ≤ B+1/1000000000000 := by
  obtain ⟨hc,hd⟩ := rate_midpoint_rounding i C D hC hD
  calc
    _ = |(I-C-σ*D)+(C-rateCentreApprox i)+σ*(D-rateFirstApprox i)| := by congr 1; ring
    _ ≤ |I-C-σ*D|+|C-rateCentreApprox i|+|σ*(D-rateFirstApprox i)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ B+1/2000000000000+1/2000000000000 := by
      gcongr
      rw [abs_mul]
      exact (mul_le_mul hσ hd (abs_nonneg _) (by norm_num)).trans (by norm_num)
    _ = _ := by ring

#print axioms rate_affine_integral_midpoint
#print axioms affine_integral_error
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
