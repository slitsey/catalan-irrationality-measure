module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign016Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign016Row0_checked : geometrySign016Row0.length=126 ∧
    denseBounds geometrySign016Row0 geometryUnitLower=geometrySign016Bound0 ∧
    denseMass geometrySign016Row0 geometryUnitBasisMass=geometrySign016Mass0 := by decide +kernel
theorem geometrySign016Row1_checked : geometrySign016Row1.length=126 ∧
    denseBounds geometrySign016Row1 geometryUnitLower=geometrySign016Bound1 ∧
    denseMass geometrySign016Row1 geometryUnitBasisMass=geometrySign016Mass1 := by decide +kernel
theorem geometrySign016Row2_checked : geometrySign016Row2.length=126 ∧
    denseBounds geometrySign016Row2 geometryUnitLower=geometrySign016Bound2 ∧
    denseMass geometrySign016Row2 geometryUnitBasisMass=geometrySign016Mass2 := by decide +kernel
theorem geometrySign016Row3_checked : geometrySign016Row3.length=126 ∧
    denseBounds geometrySign016Row3 geometryUnitLower=geometrySign016Bound3 ∧
    denseMass geometrySign016Row3 geometryUnitBasisMass=geometrySign016Mass3 := by decide +kernel
theorem geometrySign016Row4_checked : geometrySign016Row4.length=126 ∧
    denseBounds geometrySign016Row4 geometryUnitLower=geometrySign016Bound4 ∧
    denseMass geometrySign016Row4 geometryUnitBasisMass=geometrySign016Mass4 := by decide +kernel
theorem geometrySign016Source_checked : densePolynomial geometrySign016Row0 geometryUnitBasis=geometrySign016Source := by decide +kernel
theorem geometrySign016Derivative0_checked : derivative geometrySign016Source 0=densePolynomial geometrySign016Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign016Derivative1_checked : derivative geometrySign016Source 1=densePolynomial geometrySign016Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign016Derivative2_checked : derivative geometrySign016Source 2=densePolynomial geometrySign016Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign016Derivative3_checked : derivative geometrySign016Source 3=densePolynomial geometrySign016Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign016Sign_checked : geometrySign016SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
