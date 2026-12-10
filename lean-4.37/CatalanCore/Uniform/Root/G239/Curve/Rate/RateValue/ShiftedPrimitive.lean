module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.InfinityTransport

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Bornology Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

/-- Moving the logarithmic reference point does not change its constant at infinity. -/
theorem log_norm_shift_limit (c : ℂ) :
    Tendsto (fun z : ℂ => Real.log ‖z+c‖-Real.log ‖z‖)
      (cobounded ℂ) (𝓝 (0 : ℝ)) := by
  have ht : Tendsto (fun z : ℂ => 1+c*z⁻¹) (cobounded ℂ) (𝓝 (1 : ℂ)) := by
    simpa using tendsto_const_nhds.add (tendsto_inv₀_cobounded.const_mul c)
  have hl := ht.norm.log (by norm_num : ‖(1 : ℂ)‖ ≠ 0)
  norm_num only [norm_one,Real.log_one] at hl
  apply hl.congr'
  filter_upwards [eventually_ne_cobounded (0 : ℂ),eventually_ne_cobounded (-c)] with z hz hzc
  have hc : z+c ≠ 0 := by intro he; exact hzc (add_eq_zero_iff_eq_neg.mp he)
  rw [← Real.log_div (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hz),← norm_div]
  congr 2
  field_simp

/-- A real primitive regularized at a point below the half plane. -/
noncomputable def shiftedPrimitive {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) (k : Fin 4) (z : ℂ) : ℝ :=
  (C.g k z).re-(infinityCoefficient k).re*Real.log ‖z+Complex.I‖

@[simp] theorem infinityCoefficient_im (k : Fin 4) : (infinityCoefficient k).im=0 := by
  fin_cases k <;> norm_num [infinityCoefficient]

/-- The shifted real primitive has exactly the original infinity constant. -/
theorem shiftedPrimitive_limit {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) (k : Fin 4) :
    Tendsto (shiftedPrimitive C k) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im})
      (𝓝 (C.l k)) := by
  have hg := Complex.continuous_re.continuousAt.tendsto.comp (C.g_infty k)
  change Tendsto (fun z => (C.g k z-infinityCoefficient k*Complex.log z).re) _ _ at hg
  have hl := ((log_norm_shift_limit Complex.I).mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im} ≤ cobounded ℂ)).const_mul
    (infinityCoefficient k).re
  have hh := hg.sub hl
  simp only [Complex.ofReal_re,mul_zero,sub_zero] at hh
  convert hh using 1
  funext z
  simp only [Function.comp_apply,shiftedPrimitive,Complex.sub_re,Complex.mul_re,infinityCoefficient_im,
    zero_mul,sub_zero,Complex.log_re]
  ring

#print axioms log_norm_shift_limit
#print axioms shiftedPrimitive_limit
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


