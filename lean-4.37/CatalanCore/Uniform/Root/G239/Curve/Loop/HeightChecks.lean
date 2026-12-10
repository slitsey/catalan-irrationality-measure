module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootData
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightData
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightCheck
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem heightDerivatives_checked :
    heightDerivativeCheck unitBases 2048 unitScale 58 familyParameterJets.w familyParameterJets.yw
      unitU oneU threeU activeHeightInput inactiveHeightInput 8 1=true := by
  decide +kernel

theorem activeBernstein_checked : bernsteinCheck unitScale 256 activeHeightInput 40=true := by
  decide +kernel

theorem inactiveBernstein_checked : bernsteinCheck unitScale 256 inactiveHeightInput 3=true := by
  decide +kernel

theorem inactiveMidpoint_checked : midpointUpperCheck unitScale inactiveHeightInput 82 5=true := by
  decide +kernel

theorem nodeNorm_checked : complexNodeNormCheck unitScale familyDelta unitCentre 2=true := by
  decide +kernel

#print axioms heightDerivatives_checked
#print axioms activeBernstein_checked
#print axioms inactiveBernstein_checked
#print axioms inactiveMidpoint_checked
#print axioms nodeNorm_checked
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
