module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Primitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import CatalanCore.Uniform.Root.G239.Curve.Integral

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

/-- Corrected sheets integrate to primitive differences, including real endpoints. -/
theorem primitive_difference {P : Parameters} (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) (k : Fin 4)
    (γ γ' : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ t).im)
    (hi : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hint : IntervalIntegrable (fun t => γ' t*correctedSheet P C.y k (γ t)) volume 0 1) :
    (∫ t in (0 : ℝ)..1, γ' t*correctedSheet P C.y k (γ t)) =
      C.g k (γ 1)-C.g k (γ 0) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    ((C.g_cont k).comp hc hu) _ hint
  intro t ht
  have h := (C.g_deriv k (γ t) (hi t ht)).scomp t (hd t ht)
  simpa only [Function.comp_def,smul_eq_mul,correctedSheet] using h

/-- A uniform sheet error controls a regularized primitive increment. -/
theorem primitive_difference_error {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) (k : Fin 4)
    (γ γ' v : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ t).im)
    (hi : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hint : IntervalIntegrable (fun t => γ' t*correctedSheet P C.y k (γ t)) volume 0 1)
    (hv : IntervalIntegrable (fun t => γ' t*v t) volume 0 1)
    (L ε : ℝ) (hL : 0 ≤ L) (he : 0 ≤ ε)
    (hγ' : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ' t‖ ≤ L)
    (herr : ∀ t ∈ Icc (0 : ℝ) 1, ‖correctedSheet P C.y k (γ t)-v t‖ ≤ ε) :
    ‖C.g k (γ 1)-C.g k (γ 0)-(∫ t in (0 : ℝ)..1, γ' t*v t)‖ ≤ L*ε := by
  rw [← primitive_difference C k γ γ' hc hu hi hd hint]
  have hh := integral_error (fun t => correctedSheet P C.y k (γ t)) v γ'
    (fun _ => 0) 0 1 L ε hL he
    (by simpa only [add_zero] using hint) (by simpa only [add_zero] using hv)
    (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hγ')
    (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using herr)
  simpa only [add_zero,sub_zero,abs_one,mul_one] using hh

#print axioms primitive_difference
#print axioms primitive_difference_error
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


