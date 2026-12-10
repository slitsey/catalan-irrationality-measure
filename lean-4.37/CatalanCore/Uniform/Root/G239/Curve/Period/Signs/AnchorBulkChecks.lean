module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.AnchorCheckDefs
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.BulkCheckDefs
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic

theorem anchor_leftZero_checked : anchorCheck Unit.unitScale LeftZero.approximation false 1 100=true := by
  decide +kernel
#print axioms anchor_leftZero_checked

theorem anchor_leftTwo_checked : anchorCheck Unit.unitScale LeftTwo.approximation true 1 100=true := by
  decide +kernel
#print axioms anchor_leftTwo_checked

theorem anchor_rightTwo_checked : anchorCheck Unit.unitScale RightTwo.approximation true 1 100=true := by
  decide +kernel
#print axioms anchor_rightTwo_checked
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
