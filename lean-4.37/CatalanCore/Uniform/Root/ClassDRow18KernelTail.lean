module
public import CatalanCore.Uniform.Root.ClassDRow18KernelData
import all CatalanCore.Uniform.Root.ClassDRow18KernelData
import all CatalanCore.Uniform.Content.Machine.TailEmit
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
theorem classDRow18_tail_kernel : classDRow18Literal.tailEmit classDRow18X =
    some (classDRow18U,classDRow18P,classDRow18Tail) := by
  decide +kernel
#print axioms classDRow18_tail_kernel
end CatalanCore.Uniform.ClassD
