module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign033Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign033Row0_checked : geometrySign033Row0.length=126 ∧
    denseBounds geometrySign033Row0 geometryUnitLower=geometrySign033Bound0 ∧
    denseMass geometrySign033Row0 geometryUnitBasisMass=geometrySign033Mass0 := by decide +kernel
theorem geometrySign033Row1_checked : geometrySign033Row1.length=126 ∧
    denseBounds geometrySign033Row1 geometryUnitLower=geometrySign033Bound1 ∧
    denseMass geometrySign033Row1 geometryUnitBasisMass=geometrySign033Mass1 := by decide +kernel
theorem geometrySign033Row2_checked : geometrySign033Row2.length=126 ∧
    denseBounds geometrySign033Row2 geometryUnitLower=geometrySign033Bound2 ∧
    denseMass geometrySign033Row2 geometryUnitBasisMass=geometrySign033Mass2 := by decide +kernel
theorem geometrySign033Row3_checked : geometrySign033Row3.length=126 ∧
    denseBounds geometrySign033Row3 geometryUnitLower=geometrySign033Bound3 ∧
    denseMass geometrySign033Row3 geometryUnitBasisMass=geometrySign033Mass3 := by decide +kernel
theorem geometrySign033Row4_checked : geometrySign033Row4.length=126 ∧
    denseBounds geometrySign033Row4 geometryUnitLower=geometrySign033Bound4 ∧
    denseMass geometrySign033Row4 geometryUnitBasisMass=geometrySign033Mass4 := by decide +kernel
theorem geometrySign033Source_checked : densePolynomial geometrySign033Row0 geometryUnitBasis=geometrySign033Source := by decide +kernel
theorem geometrySign033Derivative0_checked : derivative geometrySign033Source 0=densePolynomial geometrySign033Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign033Derivative1_checked : derivative geometrySign033Source 1=densePolynomial geometrySign033Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign033Derivative2_checked : derivative geometrySign033Source 2=densePolynomial geometrySign033Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign033Derivative3_checked : derivative geometrySign033Source 3=densePolynomial geometrySign033Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign033Sign_checked : geometrySign033SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
