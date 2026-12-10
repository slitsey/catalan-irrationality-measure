module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.CorrectionCheck
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootData

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem zeroCorrection_checked :
    correctionComponentCheck unitBases 2048 unitScale 232 unitNormalized familyParameterJets
      zeroRoot 200000 (-107560) 1000=true := by
  decide +kernel

#print axioms zeroCorrection_checked
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
