module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign030Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign030Row0_checked : geometrySign030Row0.length=126 ∧
    denseBounds geometrySign030Row0 geometryUnitLower=geometrySign030Bound0 ∧
    denseMass geometrySign030Row0 geometryUnitBasisMass=geometrySign030Mass0 := by decide +kernel
theorem geometrySign030Row1_checked : geometrySign030Row1.length=126 ∧
    denseBounds geometrySign030Row1 geometryUnitLower=geometrySign030Bound1 ∧
    denseMass geometrySign030Row1 geometryUnitBasisMass=geometrySign030Mass1 := by decide +kernel
theorem geometrySign030Row2_checked : geometrySign030Row2.length=126 ∧
    denseBounds geometrySign030Row2 geometryUnitLower=geometrySign030Bound2 ∧
    denseMass geometrySign030Row2 geometryUnitBasisMass=geometrySign030Mass2 := by decide +kernel
theorem geometrySign030Row3_checked : geometrySign030Row3.length=126 ∧
    denseBounds geometrySign030Row3 geometryUnitLower=geometrySign030Bound3 ∧
    denseMass geometrySign030Row3 geometryUnitBasisMass=geometrySign030Mass3 := by decide +kernel
theorem geometrySign030Row4_checked : geometrySign030Row4.length=126 ∧
    denseBounds geometrySign030Row4 geometryUnitLower=geometrySign030Bound4 ∧
    denseMass geometrySign030Row4 geometryUnitBasisMass=geometrySign030Mass4 := by decide +kernel
theorem geometrySign030Source_checked : densePolynomial geometrySign030Row0 geometryUnitBasis=geometrySign030Source := by decide +kernel
theorem geometrySign030Derivative0_checked : derivative geometrySign030Source 0=densePolynomial geometrySign030Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign030Derivative1_checked : derivative geometrySign030Source 1=densePolynomial geometrySign030Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign030Derivative2_checked : derivative geometrySign030Source 2=densePolynomial geometrySign030Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign030Derivative3_checked : derivative geometrySign030Source 3=densePolynomial geometrySign030Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign030Sign_checked : geometrySign030SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
