module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign039Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign039Row0_checked : geometrySign039Row0.length=126 ∧
    denseBounds geometrySign039Row0 geometryUnitLower=geometrySign039Bound0 ∧
    denseMass geometrySign039Row0 geometryUnitBasisMass=geometrySign039Mass0 := by decide +kernel
theorem geometrySign039Row1_checked : geometrySign039Row1.length=126 ∧
    denseBounds geometrySign039Row1 geometryUnitLower=geometrySign039Bound1 ∧
    denseMass geometrySign039Row1 geometryUnitBasisMass=geometrySign039Mass1 := by decide +kernel
theorem geometrySign039Row2_checked : geometrySign039Row2.length=126 ∧
    denseBounds geometrySign039Row2 geometryUnitLower=geometrySign039Bound2 ∧
    denseMass geometrySign039Row2 geometryUnitBasisMass=geometrySign039Mass2 := by decide +kernel
theorem geometrySign039Row3_checked : geometrySign039Row3.length=126 ∧
    denseBounds geometrySign039Row3 geometryUnitLower=geometrySign039Bound3 ∧
    denseMass geometrySign039Row3 geometryUnitBasisMass=geometrySign039Mass3 := by decide +kernel
theorem geometrySign039Row4_checked : geometrySign039Row4.length=126 ∧
    denseBounds geometrySign039Row4 geometryUnitLower=geometrySign039Bound4 ∧
    denseMass geometrySign039Row4 geometryUnitBasisMass=geometrySign039Mass4 := by decide +kernel
theorem geometrySign039Source_checked : densePolynomial geometrySign039Row0 geometryUnitBasis=geometrySign039Source := by decide +kernel
theorem geometrySign039Derivative0_checked : derivative geometrySign039Source 0=densePolynomial geometrySign039Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign039Derivative1_checked : derivative geometrySign039Source 1=densePolynomial geometrySign039Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign039Derivative2_checked : derivative geometrySign039Source 2=densePolynomial geometrySign039Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign039Derivative3_checked : derivative geometrySign039Source 3=densePolynomial geometrySign039Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign039Sign_checked : geometrySign039SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
