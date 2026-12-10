module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightPositive
public import CatalanCore.Uniform.Root.G239.Curve.Loop.EndpointCheck
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct Polynomial

theorem inputFunction_real_one (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0) :
    (inputFunction p 1).re=((readIntegers p.width p.count p.packed.1).sum:ℝ)/(2*(unitScale:ℝ)) := by
  have he : 2*(unitScale:ℂ)=((2*(unitScale:ℝ):ℝ):ℂ) := by push_cast; rfl
  rw [inputFunction,he,Complex.div_ofReal_re,kernelFunction_real_sum p hb]
  simp only [mul_one,show (2:ℝ)-1=1 by norm_num,Chebyshev.T_eval_one,
    readIntegers_kernelVector p hp,List.sum_ofFn,Int.cast_sum]

theorem endpointBetweenCheck_sound (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0)
    (lo hi den : ℕ) (hcheck : endpointBetweenCheck unitScale p lo hi den=true) :
    (lo:ℝ)/(den:ℝ)<(inputFunction p 1).re ∧
      (inputFunction p 1).re<(hi:ℝ)/(den:ℝ) := by
  have hh : 0<unitScale ∧ 0<den ∧
      ((lo*2*unitScale:ℕ):ℤ)<(den:ℤ)*(readIntegers p.width p.count p.packed.1).sum ∧
      (den:ℤ)*(readIntegers p.width p.count p.packed.1).sum<((hi*2*unitScale:ℕ):ℤ) :=
    of_decide_eq_true hcheck
  have hS : (0:ℝ)<2*(unitScale:ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0<2) hh.1
  have hd : (0:ℝ)<den := by exact_mod_cast hh.2.1
  rw [inputFunction_real_one p hp hb]
  have hL : (lo:ℝ)*2*(unitScale:ℝ)<(den:ℝ)*((readIntegers p.width p.count p.packed.1).sum:ℝ) := by
    exact_mod_cast hh.2.2.1
  have hU : (den:ℝ)*((readIntegers p.width p.count p.packed.1).sum:ℝ)<(hi:ℝ)*2*(unitScale:ℝ) := by
    exact_mod_cast hh.2.2.2
  constructor
  · apply (div_lt_div_iff₀ hd hS).mpr
    nlinarith
  · apply (div_lt_div_iff₀ hS hd).mpr
    nlinarith

#print axioms endpointBetweenCheck_sound
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
