module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightResiduals.Sound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightChecks

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
open Set
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.Direct
open G239

 theorem familyHeightTerms_re (t : NodeParameter) (n : ℕ) (u0 u1 u3 q0 q1 : Kernel.Poly) (s : ℝ) :
    ((familyHeightTerms t n u0 u1 u3 q0 q1 s).getD 0 0).re=
      (n:ℝ)*((inputFunction u0 s-inputFunction u3 s)*Loop.cubicDerivative (familyData t).w s).re+
        2*(inputFunction q0 s).re+(s-1/2)*deriv (fun r => (inputFunction q0 r).re) s ∧
    ((familyHeightTerms t n u0 u1 u3 q0 q1 s).getD 1 0).re=
      (n:ℝ)*((inputFunction u1 s-(familyData t).yw-((s-1/2:ℝ):ℂ)*inputFunction u3 s)*
        Loop.cubicDerivative (familyData t).w s).re+deriv (fun r => (inputFunction q1 r).re) s := by
  constructor <;> simp [familyHeightTerms,Complex.mul_re,Complex.mul_im] <;> ring

 theorem family_height_residuals_proof (t : NodeParameter) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    |58*((zeroApprox s-threeApprox s)*Loop.cubicDerivative (familyData t).w s).re+
      2*activeHeight s+(s-1/2)*deriv activeHeight s|≤8 ∧
    |58*((oneApprox s-(familyData t).yw-((s-1/2:ℝ):ℂ)*threeApprox s)*
      Loop.cubicDerivative (familyData t).w s).re+deriv inactiveHeight s|≤1 := by
  have h := heightDerivativeCheck_sound t 58 8 1 unitU oneU threeU activeHeightInput inactiveHeightInput
    rfl rfl rfl rfl rfl (by decide) (by decide) heightDerivatives_checked s hs
  obtain ⟨he0,he1⟩ := familyHeightTerms_re t 58 unitU oneU threeU activeHeightInput inactiveHeightInput s
  rw [he0,he1] at h
  have ha : activeHeight = (fun r => (inputFunction activeHeightInput r).re) := rfl
  have hi : inactiveHeight = (fun r => (inputFunction inactiveHeightInput r).re) := rfl
  rw [ha,hi]
  simpa only [zeroApprox,oneApprox,threeApprox,Nat.cast_ofNat,Nat.cast_one] using h

#print axioms family_height_residuals_proof
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals

