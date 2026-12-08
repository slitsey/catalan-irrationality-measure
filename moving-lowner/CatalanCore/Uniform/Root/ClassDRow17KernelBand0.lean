module
public import CatalanCore.Uniform.Root.ClassDRow17KernelData
import all CatalanCore.Uniform.Root.ClassDRow17KernelData
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
set_option profiler true in
set_option profiler.threshold 1 in
private theorem classDRow17_unit1_band0_kernel :
    classDRow17Unit1Parts 0 = classDRow17Unit1CheckedParts.getD 0 [] := by
  decide +kernel
#print axioms classDRow17_unit1_band0_kernel
end CatalanCore.Uniform.ClassD
