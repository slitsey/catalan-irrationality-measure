module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootData
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem zeroRoot_checked : rootCheck unitBases 2048 unitScale unitNormalized familyParameterJets zeroRoot=true := by
  decide +kernel

theorem oneRoot_checked : rootCheck unitBases 2048 unitScale unitNormalized familyParameterJets oneRoot=true := by
  decide +kernel

theorem threeRoot_checked : rootCheck unitBases 2048 unitScale unitNormalized familyParameterJets threeRoot=true := by
  decide +kernel

#print axioms zeroRoot_checked
#print axioms oneRoot_checked
#print axioms threeRoot_checked
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
