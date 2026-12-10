module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ScalarDefs
public import CatalanCore.Uniform.Root.G239.Curve.Loop.AnchorMatchingSound
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
open Complex CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def GaussianFraction.value (p : GaussianFraction) : ℂ :=
  KernelPoint.complexPair p.numerator/(p.denominator:ℂ)

theorem fraction_add_value (p q : GaussianFraction) (hp : p.denominator≠0) (hq : q.denominator≠0) :
    (p.add q).value=p.value+q.value := by
  have hp' : (p.denominator:ℂ)≠0 := by exact_mod_cast hp
  have hq' : (q.denominator:ℂ)≠0 := by exact_mod_cast hq
  simp only [GaussianFraction.value,GaussianFraction.add,KernelPoint.complexPair,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp <;> ring

theorem fraction_neg_value (p : GaussianFraction) : p.neg.value= -p.value := by
  simp only [GaussianFraction.value,GaussianFraction.neg,KernelPoint.complexPair,Int.cast_neg]
  ring

theorem fraction_sub_value (p q : GaussianFraction) (hp : p.denominator≠0) (hq : q.denominator≠0) :
    (p.sub q).value=p.value-q.value := by
  rw [GaussianFraction.sub,fraction_add_value p q.neg hp hq,fraction_neg_value,sub_eq_add_neg]

theorem fraction_mul_value (p q : GaussianFraction) : (p.mul q).value=p.value*q.value := by
  simp only [GaussianFraction.value,GaussianFraction.mul,KernelPoint.complexPair,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Nat.cast_mul]
  rw [← mul_div_mul_comm]
  congr 1
  linear_combination -((p.numerator.2:ℂ)*(q.numerator.2:ℂ))*Complex.I_sq

theorem midpoint_value (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0) :
    G239.inputFunction p (1/2)=KernelPoint.complexPair (midpointRaw p)/(2*(G239.unitScale:ℂ)) := by
  have he := KernelPoint.point_eval p
  have hv : Coefficients.normalizer p.point=KernelPoint.complexPair (midpointRaw p) := by
    simp only [Kernel.Poly.point,Coefficients.normalizer,midpointRaw,KernelPoint.complexPair,
      Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,hb,pow_zero,div_one]
  rw [hv] at he
  rw [KernelPoint.meaning,Packed.loadPolynomial_valid p hp,hb,pow_zero,div_one] at he
  have hc := G239.circleInput_coordinate p hp hb (1/2) Complex.I (by simp)
    (by norm_num [Complex.inv_I])
  rw [← hc]
  dsimp only [G239.circleInput]
  rw [he]
  ring

theorem fraction_norm_le (p : GaussianFraction) (hp : 0<p.denominator)
    (hb : 1000000*pairL1 p.numerator≤p.denominator) : ‖p.value‖≤1/1000000 := by
  have hd : (0:ℝ)<p.denominator := by exact_mod_cast hp
  have hh : (1000000:ℝ)*(pairL1 p.numerator:ℝ)≤p.denominator := by exact_mod_cast hb
  calc
    _=‖KernelPoint.complexPair p.numerator‖/(p.denominator:ℝ) := by
      simp only [GaussianFraction.value,norm_div,Complex.norm_natCast]
    _≤(pairL1 p.numerator:ℝ)/(p.denominator:ℝ) :=
      div_le_div_of_nonneg_right (complexPair_norm_le _) hd.le
    _≤_ := (div_le_iff₀ hd).mpr (by linarith)
#print axioms midpoint_value
end CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
