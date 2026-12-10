module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightResiduals.Proof
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyEnclosures
public import CatalanCore.Uniform.Root.G239.Curve.Loop.SemanticInputs.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightData
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightMidpoint
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Cubic
public import CatalanCore.Uniform.Root.G239.Curve.Fields
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Function

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open Set
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.Direct

/-! Public semantic targets. These theorem bodies
are the outstanding interpretation work, not additional numerical assumptions. -/

theorem family_sheet_enclosures (t : NodeParameter) :
    ∃ u0 u3 : ℝ → ℂ, ContinuousOn u0 (Icc 0 1) ∧ ContinuousOn u3 (Icc 0 1) ∧
      (∀ s∈Icc (0:ℝ) 1, ‖u0 s-zeroApprox s‖≤1/1000 ∧
        ‖(familyPrepared t).y 1 (cubicPath (familyData t).w s)-oneApprox s‖≤1/10000 ∧
        ‖u3 s-threeApprox s‖≤1/1000) ∧
      (∀ s∈Ioo (0:ℝ) 1,
        (familyPrepared t).y 0 (cubicPath (familyData t).w s)=
          (familyData t).yw+((s-1/2:ℝ):ℂ)*u0 s ∧
        (familyPrepared t).y 3 (cubicPath (familyData t).w s)=
          (familyData t).yw+((s-1/2:ℝ):ℂ)*u3 s) := by
  exact family_sheet_enclosures_proof t

theorem family_height_residuals (t : NodeParameter) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    |58*((zeroApprox s-threeApprox s)*cubicDerivative (familyData t).w s).re+
        2*activeHeight s+(s-1/2)*deriv activeHeight s|≤8 ∧
    |58*((oneApprox s-(familyData t).yw-((s-1/2:ℝ):ℂ)*threeApprox s)*
        cubicDerivative (familyData t).w s).re+deriv inactiveHeight s|≤1 := by
  exact HeightResiduals.family_height_residuals_proof t s hs

theorem height_input_bounds :
    (∀ s∈Icc (0:ℝ) 1, 40 ≤ activeHeight s ∧ 3 ≤ inactiveHeight s) ∧
      inactiveHeight (1/2)≤82/5 := by
  exact ⟨fun s hs => ⟨activeHeight_lower s hs,inactiveHeight_lower s hs⟩,
    inactiveHeight_midpoint⟩

#print axioms height_input_bounds

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
