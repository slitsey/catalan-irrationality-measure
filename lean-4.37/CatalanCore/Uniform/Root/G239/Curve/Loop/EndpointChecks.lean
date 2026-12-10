module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootData
public import CatalanCore.Uniform.Root.G239.Curve.Loop.EndpointCheck
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
theorem endpoint_positions_checked :
    endpointBetweenCheck unitScale unitU 55 56 10=true ∧
    endpointBetweenCheck unitScale oneU 13 14 10=true ∧
    endpointBetweenCheck unitScale threeU 5 7 10=true := by
  decide +kernel
#print axioms endpoint_positions_checked
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
