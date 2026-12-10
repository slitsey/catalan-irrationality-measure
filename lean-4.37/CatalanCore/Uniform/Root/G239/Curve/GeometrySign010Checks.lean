module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign010Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign010Row0_checked : geometrySign010Row0.length=126 ∧
    denseBounds geometrySign010Row0 geometryUnitLower=geometrySign010Bound0 ∧
    denseMass geometrySign010Row0 geometryUnitBasisMass=geometrySign010Mass0 := by decide +kernel
theorem geometrySign010Row1_checked : geometrySign010Row1.length=126 ∧
    denseBounds geometrySign010Row1 geometryUnitLower=geometrySign010Bound1 ∧
    denseMass geometrySign010Row1 geometryUnitBasisMass=geometrySign010Mass1 := by decide +kernel
theorem geometrySign010Row2_checked : geometrySign010Row2.length=126 ∧
    denseBounds geometrySign010Row2 geometryUnitLower=geometrySign010Bound2 ∧
    denseMass geometrySign010Row2 geometryUnitBasisMass=geometrySign010Mass2 := by decide +kernel
theorem geometrySign010Row3_checked : geometrySign010Row3.length=126 ∧
    denseBounds geometrySign010Row3 geometryUnitLower=geometrySign010Bound3 ∧
    denseMass geometrySign010Row3 geometryUnitBasisMass=geometrySign010Mass3 := by decide +kernel
theorem geometrySign010Row4_checked : geometrySign010Row4.length=126 ∧
    denseBounds geometrySign010Row4 geometryUnitLower=geometrySign010Bound4 ∧
    denseMass geometrySign010Row4 geometryUnitBasisMass=geometrySign010Mass4 := by decide +kernel
theorem geometrySign010Source_checked : densePolynomial geometrySign010Row0 geometryUnitBasis=geometrySign010Source := by decide +kernel
theorem geometrySign010Derivative0_checked : derivative geometrySign010Source 0=densePolynomial geometrySign010Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign010Derivative1_checked : derivative geometrySign010Source 1=densePolynomial geometrySign010Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign010Derivative2_checked : derivative geometrySign010Source 2=densePolynomial geometrySign010Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign010Derivative3_checked : derivative geometrySign010Source 3=densePolynomial geometrySign010Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign010Sign_checked : geometrySign010SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
