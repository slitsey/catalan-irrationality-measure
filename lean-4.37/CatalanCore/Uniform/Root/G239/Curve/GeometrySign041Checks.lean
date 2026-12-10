module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign041Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign041Row0_checked : geometrySign041Row0.length=126 ∧
    denseBounds geometrySign041Row0 geometryUnitLower=geometrySign041Bound0 ∧
    denseMass geometrySign041Row0 geometryUnitBasisMass=geometrySign041Mass0 := by decide +kernel
theorem geometrySign041Row1_checked : geometrySign041Row1.length=126 ∧
    denseBounds geometrySign041Row1 geometryUnitLower=geometrySign041Bound1 ∧
    denseMass geometrySign041Row1 geometryUnitBasisMass=geometrySign041Mass1 := by decide +kernel
theorem geometrySign041Row2_checked : geometrySign041Row2.length=126 ∧
    denseBounds geometrySign041Row2 geometryUnitLower=geometrySign041Bound2 ∧
    denseMass geometrySign041Row2 geometryUnitBasisMass=geometrySign041Mass2 := by decide +kernel
theorem geometrySign041Row3_checked : geometrySign041Row3.length=126 ∧
    denseBounds geometrySign041Row3 geometryUnitLower=geometrySign041Bound3 ∧
    denseMass geometrySign041Row3 geometryUnitBasisMass=geometrySign041Mass3 := by decide +kernel
theorem geometrySign041Row4_checked : geometrySign041Row4.length=126 ∧
    denseBounds geometrySign041Row4 geometryUnitLower=geometrySign041Bound4 ∧
    denseMass geometrySign041Row4 geometryUnitBasisMass=geometrySign041Mass4 := by decide +kernel
theorem geometrySign041Source_checked : densePolynomial geometrySign041Row0 geometryUnitBasis=geometrySign041Source := by decide +kernel
theorem geometrySign041Derivative0_checked : derivative geometrySign041Source 0=densePolynomial geometrySign041Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign041Derivative1_checked : derivative geometrySign041Source 1=densePolynomial geometrySign041Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign041Derivative2_checked : derivative geometrySign041Source 2=densePolynomial geometrySign041Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign041Derivative3_checked : derivative geometrySign041Source 3=densePolynomial geometrySign041Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign041Sign_checked : geometrySign041SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
