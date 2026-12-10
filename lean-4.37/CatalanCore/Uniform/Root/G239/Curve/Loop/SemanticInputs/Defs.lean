module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootData
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Function

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

/-- The input polynomial as a function of the real path coordinate. All supplied inputs have bits=0. -/
noncomputable def inputFunction (p : Kernel.Poly) (s : ℝ) : ℂ :=
  Packed.kernelFunction p 0 1 s/(2*(unitScale:ℂ))
noncomputable def zeroApprox : ℝ → ℂ := inputFunction unitU
noncomputable def oneApprox : ℝ → ℂ := inputFunction oneU
noncomputable def threeApprox : ℝ → ℂ := inputFunction threeU
noncomputable def activeHeight (s : ℝ) : ℝ := (inputFunction activeHeightInput s).re
noncomputable def inactiveHeight (s : ℝ) : ℝ := (inputFunction inactiveHeightInput s).re

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
