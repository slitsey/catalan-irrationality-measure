module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.InputMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.InputPointArithmetic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelPoint

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Lowner.Integrals


theorem inputFunction_half_point (p : Kernel.Poly) (hp : p.valid=true) (hbits : p.bits=0) :
    inputFunction p (1/2)=KernelPoint.complexPair (inputPointInteger p)/(2*(unitScale : ℂ)) := by
  have hc := circleInput_coordinate p hp hbits (1/2) Complex.I (by simp) (by simp)
  have he : Coefficients.normalizer p.point=KernelPoint.complexPair (inputPointInteger p) := by
    simp only [Kernel.Poly.point,Coefficients.normalizer,KernelPoint.complexPair,inputPointInteger,
      hbits,pow_zero,Rat.cast_div,Rat.cast_intCast,Rat.cast_one,div_one]
  have hh := KernelPoint.point_eval p
  rw [he] at hh
  rw [←hc,hh]
  simp only [circleInput,KernelPoint.meaning]
  rw [Packed.loadPolynomial_valid p hp]
  simp only [hbits,pow_zero,div_one]
  ring

#print axioms inputFunction_half_point
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
