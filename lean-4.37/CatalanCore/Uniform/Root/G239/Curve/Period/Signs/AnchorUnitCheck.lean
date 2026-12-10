module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.AnchorCheckDefs
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.UnitData
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
theorem anchor_unit_checked : anchorCheck Unit.unitScale Unit.unitApproximation false 1 100=true := by
  decide +kernel
#print axioms anchor_unit_checked
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
