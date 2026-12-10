module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign000Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign000Row0_checked : geometrySign000Row0.length=126 ∧
    denseBounds geometrySign000Row0 geometryUnitLower=geometrySign000Bound0 ∧
    denseMass geometrySign000Row0 geometryUnitBasisMass=geometrySign000Mass0 := by decide +kernel
theorem geometrySign000Row1_checked : geometrySign000Row1.length=126 ∧
    denseBounds geometrySign000Row1 geometryUnitLower=geometrySign000Bound1 ∧
    denseMass geometrySign000Row1 geometryUnitBasisMass=geometrySign000Mass1 := by decide +kernel
theorem geometrySign000Row2_checked : geometrySign000Row2.length=126 ∧
    denseBounds geometrySign000Row2 geometryUnitLower=geometrySign000Bound2 ∧
    denseMass geometrySign000Row2 geometryUnitBasisMass=geometrySign000Mass2 := by decide +kernel
theorem geometrySign000Row3_checked : geometrySign000Row3.length=126 ∧
    denseBounds geometrySign000Row3 geometryUnitLower=geometrySign000Bound3 ∧
    denseMass geometrySign000Row3 geometryUnitBasisMass=geometrySign000Mass3 := by decide +kernel
theorem geometrySign000Row4_checked : geometrySign000Row4.length=126 ∧
    denseBounds geometrySign000Row4 geometryUnitLower=geometrySign000Bound4 ∧
    denseMass geometrySign000Row4 geometryUnitBasisMass=geometrySign000Mass4 := by decide +kernel
theorem geometrySign000Source_checked : densePolynomial geometrySign000Row0 geometryUnitBasis=geometrySign000Source := by decide +kernel
theorem geometrySign000Derivative0_checked : derivative geometrySign000Source 0=densePolynomial geometrySign000Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign000Derivative1_checked : derivative geometrySign000Source 1=densePolynomial geometrySign000Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign000Derivative2_checked : derivative geometrySign000Source 2=densePolynomial geometrySign000Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign000Derivative3_checked : derivative geometrySign000Source 3=densePolynomial geometrySign000Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign000Sign_checked : geometrySign000SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
