module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign011Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign011Row0_checked : geometrySign011Row0.length=126 ∧
    denseBounds geometrySign011Row0 geometryUnitLower=geometrySign011Bound0 ∧
    denseMass geometrySign011Row0 geometryUnitBasisMass=geometrySign011Mass0 := by decide +kernel
theorem geometrySign011Row1_checked : geometrySign011Row1.length=126 ∧
    denseBounds geometrySign011Row1 geometryUnitLower=geometrySign011Bound1 ∧
    denseMass geometrySign011Row1 geometryUnitBasisMass=geometrySign011Mass1 := by decide +kernel
theorem geometrySign011Row2_checked : geometrySign011Row2.length=126 ∧
    denseBounds geometrySign011Row2 geometryUnitLower=geometrySign011Bound2 ∧
    denseMass geometrySign011Row2 geometryUnitBasisMass=geometrySign011Mass2 := by decide +kernel
theorem geometrySign011Row3_checked : geometrySign011Row3.length=126 ∧
    denseBounds geometrySign011Row3 geometryUnitLower=geometrySign011Bound3 ∧
    denseMass geometrySign011Row3 geometryUnitBasisMass=geometrySign011Mass3 := by decide +kernel
theorem geometrySign011Row4_checked : geometrySign011Row4.length=126 ∧
    denseBounds geometrySign011Row4 geometryUnitLower=geometrySign011Bound4 ∧
    denseMass geometrySign011Row4 geometryUnitBasisMass=geometrySign011Mass4 := by decide +kernel
theorem geometrySign011Source_checked : densePolynomial geometrySign011Row0 geometryUnitBasis=geometrySign011Source := by decide +kernel
theorem geometrySign011Derivative0_checked : derivative geometrySign011Source 0=densePolynomial geometrySign011Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign011Derivative1_checked : derivative geometrySign011Source 1=densePolynomial geometrySign011Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign011Derivative2_checked : derivative geometrySign011Source 2=densePolynomial geometrySign011Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign011Derivative3_checked : derivative geometrySign011Source 3=densePolynomial geometrySign011Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign011Sign_checked : geometrySign011SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
