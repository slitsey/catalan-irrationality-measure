module
public import CatalanCore.Uniform.Root.ClassDRow19KernelData
import all CatalanCore.Uniform.Root.ClassDRow19KernelData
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
private theorem classDRow19_unit1_band10_kernel :
    classDRow19Unit1Parts 10 = classDRow19Unit1CheckedParts.getD 10 [] := by
  decide +kernel
#print axioms classDRow19_unit1_band10_kernel
end CatalanCore.Uniform.ClassD
