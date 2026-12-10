module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ScalarDefs
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
theorem scalarMiddle_checked : scalarMiddleCheck=true := by
  decide +kernel
#print axioms scalarMiddle_checked
end CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
