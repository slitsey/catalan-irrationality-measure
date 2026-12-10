module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign006Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign006Row0_checked : geometrySign006Row0.length=126 ∧
    denseBounds geometrySign006Row0 geometryUnitLower=geometrySign006Bound0 ∧
    denseMass geometrySign006Row0 geometryUnitBasisMass=geometrySign006Mass0 := by decide +kernel
theorem geometrySign006Row1_checked : geometrySign006Row1.length=126 ∧
    denseBounds geometrySign006Row1 geometryUnitLower=geometrySign006Bound1 ∧
    denseMass geometrySign006Row1 geometryUnitBasisMass=geometrySign006Mass1 := by decide +kernel
theorem geometrySign006Row2_checked : geometrySign006Row2.length=126 ∧
    denseBounds geometrySign006Row2 geometryUnitLower=geometrySign006Bound2 ∧
    denseMass geometrySign006Row2 geometryUnitBasisMass=geometrySign006Mass2 := by decide +kernel
theorem geometrySign006Row3_checked : geometrySign006Row3.length=126 ∧
    denseBounds geometrySign006Row3 geometryUnitLower=geometrySign006Bound3 ∧
    denseMass geometrySign006Row3 geometryUnitBasisMass=geometrySign006Mass3 := by decide +kernel
theorem geometrySign006Row4_checked : geometrySign006Row4.length=126 ∧
    denseBounds geometrySign006Row4 geometryUnitLower=geometrySign006Bound4 ∧
    denseMass geometrySign006Row4 geometryUnitBasisMass=geometrySign006Mass4 := by decide +kernel
theorem geometrySign006Source_checked : densePolynomial geometrySign006Row0 geometryUnitBasis=geometrySign006Source := by decide +kernel
theorem geometrySign006Derivative0_checked : derivative geometrySign006Source 0=densePolynomial geometrySign006Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign006Derivative1_checked : derivative geometrySign006Source 1=densePolynomial geometrySign006Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign006Derivative2_checked : derivative geometrySign006Source 2=densePolynomial geometrySign006Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign006Derivative3_checked : derivative geometrySign006Source 3=densePolynomial geometrySign006Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign006Sign_checked : geometrySign006SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
