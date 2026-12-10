module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HalfCheckDefs
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic

theorem halfLeftTwo_checked : checkedInput HalfLeftTwo.coordinates HalfLeftTwo.approximation HalfLeftTwo.inverse=true := by
  decide +kernel
#print axioms halfLeftTwo_checked

theorem halfRightZero_checked : checkedInput HalfRightZero.coordinates HalfRightZero.approximation HalfRightZero.inverse=true := by
  decide +kernel
#print axioms halfRightZero_checked

theorem halfRightTwo_checked : checkedInput HalfRightTwo.coordinates HalfRightTwo.approximation HalfRightTwo.inverse=true := by
  decide +kernel
#print axioms halfRightTwo_checked

theorem anchor_halfLeftZero_checked : anchorCheck Unit.unitScale HalfLeftZero.approximation false 1 100=true := by
  decide +kernel
#print axioms anchor_halfLeftZero_checked

theorem anchor_halfLeftTwo_checked : anchorCheck Unit.unitScale HalfLeftTwo.approximation true 1 100=true := by
  decide +kernel
#print axioms anchor_halfLeftTwo_checked

theorem anchor_halfRightZero_checked : anchorCheck Unit.unitScale HalfRightZero.approximation false 1 100=true := by
  decide +kernel
#print axioms anchor_halfRightZero_checked

theorem anchor_halfRightTwo_checked : anchorCheck Unit.unitScale HalfRightTwo.approximation true 1 100=true := by
  decide +kernel
#print axioms anchor_halfRightTwo_checked

theorem candidateHalfLeft_checked : candidateHalfLeftCheck=true := by
  decide +kernel
#print axioms candidateHalfLeft_checked

theorem candidateHalfRight_checked : candidateHalfRightCheck=true := by
  decide +kernel
#print axioms candidateHalfRight_checked

theorem integralHalfLeft_checked : integralHalfLeftCheck=true := by
  decide +kernel
#print axioms integralHalfLeft_checked

theorem integralHalfRight_checked : integralHalfRightCheck=true := by
  decide +kernel
#print axioms integralHalfRight_checked
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
