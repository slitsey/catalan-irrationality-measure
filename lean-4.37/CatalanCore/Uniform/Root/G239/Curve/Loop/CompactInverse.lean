module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.QuarticSource

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

/-- The representative evaluates the full transformed derivative and inverse defect from inputs. -/
def inverseDefectCheck (bases : Powers) (width depth : ℕ) (d : Normalized)
    (v0 v1 v2 v3 w yw : Poly) (u j : Kernel.Poly) (num den : ℕ) : Bool :=
  let U := Poly.input width u ⟨1,0,0,1⟩
  let J := Poly.input width j ⟨1,0,0,1⟩
  let B := activeDerivativePacked bases width d v0 v1 v2 v3 w yw U
  let defect := (Poly.integer 1).add bases width (J.mul B).neg
  u.valid && j.valid && defect.boundCheck bases width depth num den

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
