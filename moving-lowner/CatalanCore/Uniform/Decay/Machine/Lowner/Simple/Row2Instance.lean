module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Carrier
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root.Design
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Rows
 theorem row2_design (s : ℚ) (hs : s=1/3 ∨ s=2/3) :
    DesignData row2 (Row2.Root.design s hs) := by
  refine ⟨?_,Row2.Root.design_poleCount s hs,?_,?_⟩
  · convert Row2.Root.design_blocks s hs using 1 <;> norm_num [row2]
  · intro i
    exact (Row2.Root.design_poles s hs i).2.1
  · intro i
    exact (Row2.Root.design_poles s hs i).2.2.2.1
#print axioms row2_design
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Rows
