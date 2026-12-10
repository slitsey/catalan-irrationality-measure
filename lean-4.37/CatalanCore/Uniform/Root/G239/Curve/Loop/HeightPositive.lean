module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.InputReal
public import CatalanCore.Uniform.Root.G239.Curve.Loop.BernsteinCheckSound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightChecks
public import CatalanCore.Uniform.Root.G239.Curve.Loop.SemanticInputs.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Loop.DataBindings
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

theorem bernsteinCheck_valid (scale N lower : ℕ) (p : Kernel.Poly)
    (h : bernsteinCheck scale N p lower=true) : p.valid=true := by
  simp only [bernsteinCheck,Bool.and_eq_true] at h
  exact h.1.1.1

namespace G239

theorem inputFunction_real (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0) (s : ℝ) :
    (inputFunction p s).re=
      (realPowerPolynomial (chebyshevPower (positiveChebyshev p))).eval s/(2*(unitScale:ℝ)) := by
  have he : (2*(unitScale:ℂ))=((2*(unitScale:ℝ):ℝ):ℂ) := by push_cast; rfl
  rw [inputFunction,he,Complex.div_ofReal_re,kernelFunction_real_power p hp hb]

theorem checked_input_lower (p : Kernel.Poly) (N lower : ℕ)
    (h : bernsteinCheck unitScale N p lower=true) (hb : p.bits=0)
    (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : (lower:ℝ)≤(inputFunction p s).re := by
  rw [inputFunction_real p (bernsteinCheck_valid _ _ _ p h) hb]
  have hS : (0:ℝ)<unitScale := by exact_mod_cast unitScale_pos
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*(unitScale:ℝ))).mpr
  have hh := bernsteinCheck_power_lower unitScale N p lower h s hs
  push_cast at hh
  nlinarith

theorem activeHeight_lower (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : 40≤activeHeight s := by
  exact checked_input_lower activeHeightInput 256 40 activeBernstein_checked rfl s hs

theorem inactiveHeight_lower (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : 3≤ inactiveHeight s := by
  exact checked_input_lower inactiveHeightInput 256 3 inactiveBernstein_checked rfl s hs

#print axioms activeHeight_lower
#print axioms inactiveHeight_lower
end G239
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
