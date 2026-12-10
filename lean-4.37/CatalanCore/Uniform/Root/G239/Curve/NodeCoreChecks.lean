module
public import CatalanCore.Uniform.Root.G239.Curve.NodeCoreData
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
theorem nodeCore_checked : nodeCoreCheck=true := by decide +kernel
#print axioms nodeCore_checked
end CatalanCore.Uniform.Root.G239.Curve
