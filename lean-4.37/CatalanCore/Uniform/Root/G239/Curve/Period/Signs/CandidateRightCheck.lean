module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CandidateInstances

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 0
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic

theorem candidateRight_checked : candidateRightCheck = true := by
  decide +kernel

#print axioms candidateRight_checked
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
