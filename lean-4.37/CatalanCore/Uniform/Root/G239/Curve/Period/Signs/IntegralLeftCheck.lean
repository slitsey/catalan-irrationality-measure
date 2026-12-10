module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.IntegralCheckDefs
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.BulkCheckDefs

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic

theorem integralLeft_checked :
    integralSignCheck Unit.unitBases 1024 LeftZero.approximation LeftTwo.approximation false 3 200000000 = true := by
  decide +kernel

#print axioms integralLeft_checked
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
