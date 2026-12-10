module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyData
public meta import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyData

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

#eval affineFamilyCheck

theorem affineFamily_checked : affineFamilyCheck=true := by decide +kernel

#print axioms affineFamily_checked
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
