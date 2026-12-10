module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.UnitData

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic.Unit

def periodRootUnitCheck : Bool :=
  (unitCheck unitBases 1024 unitNormalized unitCoordinates unitPath unitApproximation unitInverse unitThresholds) &&
    decide (unitApproximation.integerMass ≤ 3*unitScale ∧ unitInverse.integerMass ≤ 3*unitScale)

theorem periodRootUnit_checked : periodRootUnitCheck = true := by
  decide +kernel

#print axioms periodRootUnit_checked
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic.Unit
