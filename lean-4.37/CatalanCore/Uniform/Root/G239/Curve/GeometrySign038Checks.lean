module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign038Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign038Row0_checked : geometrySign038Row0.length=126 ∧
    denseBounds geometrySign038Row0 geometryUnitLower=geometrySign038Bound0 ∧
    denseMass geometrySign038Row0 geometryUnitBasisMass=geometrySign038Mass0 := by decide +kernel
theorem geometrySign038Row1_checked : geometrySign038Row1.length=126 ∧
    denseBounds geometrySign038Row1 geometryUnitLower=geometrySign038Bound1 ∧
    denseMass geometrySign038Row1 geometryUnitBasisMass=geometrySign038Mass1 := by decide +kernel
theorem geometrySign038Row2_checked : geometrySign038Row2.length=126 ∧
    denseBounds geometrySign038Row2 geometryUnitLower=geometrySign038Bound2 ∧
    denseMass geometrySign038Row2 geometryUnitBasisMass=geometrySign038Mass2 := by decide +kernel
theorem geometrySign038Row3_checked : geometrySign038Row3.length=126 ∧
    denseBounds geometrySign038Row3 geometryUnitLower=geometrySign038Bound3 ∧
    denseMass geometrySign038Row3 geometryUnitBasisMass=geometrySign038Mass3 := by decide +kernel
theorem geometrySign038Row4_checked : geometrySign038Row4.length=126 ∧
    denseBounds geometrySign038Row4 geometryUnitLower=geometrySign038Bound4 ∧
    denseMass geometrySign038Row4 geometryUnitBasisMass=geometrySign038Mass4 := by decide +kernel
theorem geometrySign038Source_checked : densePolynomial geometrySign038Row0 geometryUnitBasis=geometrySign038Source := by decide +kernel
theorem geometrySign038Derivative0_checked : derivative geometrySign038Source 0=densePolynomial geometrySign038Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign038Derivative1_checked : derivative geometrySign038Source 1=densePolynomial geometrySign038Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign038Derivative2_checked : derivative geometrySign038Source 2=densePolynomial geometrySign038Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign038Derivative3_checked : derivative geometrySign038Source 3=densePolynomial geometrySign038Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign038Sign_checked : geometrySign038SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
