module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightPositive
public import CatalanCore.Uniform.Root.G239.Curve.Loop.InputMeaning
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelPoint
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct Polynomial

theorem input_midpoint (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0) :
    (inputFunction p (1/2)).re=((midpointRaw p).1:ℝ)/(2*(unitScale:ℝ)) := by
  have hv : KernelPoint.meaning p Complex.I=Packed.polyValue p Complex.I := by
    rw [KernelPoint.meaning,Packed.loadPolynomial_valid p hp]
    rfl
  have ht := KernelPoint.point_eval p
  rw [hv] at ht
  have he : Lowner.Integrals.Coefficients.normalizer p.point=KernelPoint.complexPair (midpointRaw p) := by
    simp only [Kernel.Poly.point,Lowner.Integrals.Coefficients.normalizer,midpointRaw,
      KernelPoint.complexPair,hb,pow_zero,Rat.cast_div,Rat.cast_intCast,Rat.cast_one,div_one]
  rw [he] at ht
  have hc := circleInput_coordinate p hp hb (1/2) Complex.I (by simp)
    (by norm_num [Complex.inv_I])
  have hr : circleInput p Complex.I=Packed.polyValue p Complex.I/(2*(unitScale:ℂ)) := by
    simp only [circleInput,Packed.polyValue,hb,pow_zero,div_one]
    ring
  rw [hr,← ht] at hc
  rw [← hc]
  have hden : 2*(unitScale:ℂ)=((2*(unitScale:ℝ):ℝ):ℂ) := by push_cast; rfl
  rw [hden,Complex.div_ofReal_re]
  simp [KernelPoint.complexPair]

theorem inactiveHeight_midpoint : inactiveHeight (1/2)≤82/5 := by
  have hh := inactiveMidpoint_checked
  simp only [midpointUpperCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨hp,hS,hd,hbound⟩ := hh
  change (inputFunction inactiveHeightInput (1/2)).re≤82/5
  rw [input_midpoint inactiveHeightInput hp rfl]
  have hSp : (0:ℝ)<unitScale := by exact_mod_cast hS
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(unitScale:ℝ))).mpr
  have hb : (5:ℝ)*((midpointRaw inactiveHeightInput).1:ℝ)≤82*2*(unitScale:ℝ) := by
    exact_mod_cast hbound
  linarith

#print axioms inactiveHeight_midpoint
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
