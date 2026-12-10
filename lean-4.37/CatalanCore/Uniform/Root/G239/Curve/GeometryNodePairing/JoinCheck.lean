module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.JoinCheckDefs
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
theorem joinRoot_checked : joinRootCheck=true := by
  decide +kernel
#print axioms joinRoot_checked
end CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
