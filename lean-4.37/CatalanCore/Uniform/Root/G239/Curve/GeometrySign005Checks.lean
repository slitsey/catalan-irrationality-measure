module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign005Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign005Row0_checked : geometrySign005Row0.length=126 ∧
    denseBounds geometrySign005Row0 geometryUnitLower=geometrySign005Bound0 ∧
    denseMass geometrySign005Row0 geometryUnitBasisMass=geometrySign005Mass0 := by decide +kernel
theorem geometrySign005Row1_checked : geometrySign005Row1.length=126 ∧
    denseBounds geometrySign005Row1 geometryUnitLower=geometrySign005Bound1 ∧
    denseMass geometrySign005Row1 geometryUnitBasisMass=geometrySign005Mass1 := by decide +kernel
theorem geometrySign005Row2_checked : geometrySign005Row2.length=126 ∧
    denseBounds geometrySign005Row2 geometryUnitLower=geometrySign005Bound2 ∧
    denseMass geometrySign005Row2 geometryUnitBasisMass=geometrySign005Mass2 := by decide +kernel
theorem geometrySign005Row3_checked : geometrySign005Row3.length=126 ∧
    denseBounds geometrySign005Row3 geometryUnitLower=geometrySign005Bound3 ∧
    denseMass geometrySign005Row3 geometryUnitBasisMass=geometrySign005Mass3 := by decide +kernel
theorem geometrySign005Row4_checked : geometrySign005Row4.length=126 ∧
    denseBounds geometrySign005Row4 geometryUnitLower=geometrySign005Bound4 ∧
    denseMass geometrySign005Row4 geometryUnitBasisMass=geometrySign005Mass4 := by decide +kernel
theorem geometrySign005Source_checked : densePolynomial geometrySign005Row0 geometryUnitBasis=geometrySign005Source := by decide +kernel
theorem geometrySign005Derivative0_checked : derivative geometrySign005Source 0=densePolynomial geometrySign005Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign005Derivative1_checked : derivative geometrySign005Source 1=densePolynomial geometrySign005Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign005Derivative2_checked : derivative geometrySign005Source 2=densePolynomial geometrySign005Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign005Derivative3_checked : derivative geometrySign005Source 3=densePolynomial geometrySign005Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign005Sign_checked : geometrySign005SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
