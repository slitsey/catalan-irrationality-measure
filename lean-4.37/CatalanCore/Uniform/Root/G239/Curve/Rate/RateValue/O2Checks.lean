module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.O2Data

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Arithmetic.O2

theorem checked : check=true := by
  decide +kernel

#print axioms checked
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Arithmetic.O2
