module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.BulkCheckDefs
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HalfLeftZeroData
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
theorem halfLeftZero_checked : checkedInput HalfLeftZero.coordinates HalfLeftZero.approximation HalfLeftZero.inverse=true := by
  decide +kernel
#print axioms halfLeftZero_checked
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
