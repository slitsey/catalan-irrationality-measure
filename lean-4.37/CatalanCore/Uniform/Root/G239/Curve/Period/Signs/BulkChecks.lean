module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.BulkCheckDefs

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic

theorem leftZero_checked : checkedInput LeftZero.coordinates LeftZero.approximation LeftZero.inverse = true := by
  decide +kernel

theorem leftTwo_checked : checkedInput LeftTwo.coordinates LeftTwo.approximation LeftTwo.inverse = true := by
  decide +kernel

theorem rightTwo_checked : checkedInput RightTwo.coordinates RightTwo.approximation RightTwo.inverse = true := by
  decide +kernel

#print axioms leftZero_checked
#print axioms leftTwo_checked
#print axioms rightTwo_checked
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
