module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign048Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign048Row0_checked : geometrySign048Row0.length=126 ∧
    denseBounds geometrySign048Row0 geometryUnitLower=geometrySign048Bound0 ∧
    denseMass geometrySign048Row0 geometryUnitBasisMass=geometrySign048Mass0 := by decide +kernel
theorem geometrySign048Row1_checked : geometrySign048Row1.length=126 ∧
    denseBounds geometrySign048Row1 geometryUnitLower=geometrySign048Bound1 ∧
    denseMass geometrySign048Row1 geometryUnitBasisMass=geometrySign048Mass1 := by decide +kernel
theorem geometrySign048Row2_checked : geometrySign048Row2.length=126 ∧
    denseBounds geometrySign048Row2 geometryUnitLower=geometrySign048Bound2 ∧
    denseMass geometrySign048Row2 geometryUnitBasisMass=geometrySign048Mass2 := by decide +kernel
theorem geometrySign048Row3_checked : geometrySign048Row3.length=126 ∧
    denseBounds geometrySign048Row3 geometryUnitLower=geometrySign048Bound3 ∧
    denseMass geometrySign048Row3 geometryUnitBasisMass=geometrySign048Mass3 := by decide +kernel
theorem geometrySign048Row4_checked : geometrySign048Row4.length=126 ∧
    denseBounds geometrySign048Row4 geometryUnitLower=geometrySign048Bound4 ∧
    denseMass geometrySign048Row4 geometryUnitBasisMass=geometrySign048Mass4 := by decide +kernel
theorem geometrySign048Source_checked : densePolynomial geometrySign048Row0 geometryUnitBasis=geometrySign048Source := by decide +kernel
theorem geometrySign048Derivative0_checked : derivative geometrySign048Source 0=densePolynomial geometrySign048Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign048Derivative1_checked : derivative geometrySign048Source 1=densePolynomial geometrySign048Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign048Derivative2_checked : derivative geometrySign048Source 2=densePolynomial geometrySign048Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign048Derivative3_checked : derivative geometrySign048Source 3=densePolynomial geometrySign048Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign048Sign_checked : geometrySign048SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
