module
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBranchChoice
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.RH
noncomputable def geometryEnds (t : NodeParameter) : Ends where
  uL := branchRoot t 0
  cb := branchRoot t 1
  s₁ := branchRoot t 2
  s₂ := branchRoot t 3
  m₁ := branchRoot t 4
  m₂ := branchRoot t 5
  order := by
    have h0 := branchRoot_bracket t 0
    have h1 := branchRoot_bracket t 1
    have h2 := branchRoot_bracket t 2
    have h3 := branchRoot_bracket t 3
    have h4 := branchRoot_bracket t 4
    have h5 := branchRoot_bracket t 5
    norm_num [familyBranchLower,familyBranchUpper] at h0 h1 h2 h3 h4 h5
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,
      by linarith,by linarith,by linarith⟩
end CatalanCore.Uniform.Root.G239.Curve
