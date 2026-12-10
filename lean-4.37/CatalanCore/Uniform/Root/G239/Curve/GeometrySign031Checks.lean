module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign031Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign031Row0_checked : geometrySign031Row0.length=126 ∧
    denseBounds geometrySign031Row0 geometryUnitLower=geometrySign031Bound0 ∧
    denseMass geometrySign031Row0 geometryUnitBasisMass=geometrySign031Mass0 := by decide +kernel
theorem geometrySign031Row1_checked : geometrySign031Row1.length=126 ∧
    denseBounds geometrySign031Row1 geometryUnitLower=geometrySign031Bound1 ∧
    denseMass geometrySign031Row1 geometryUnitBasisMass=geometrySign031Mass1 := by decide +kernel
theorem geometrySign031Row2_checked : geometrySign031Row2.length=126 ∧
    denseBounds geometrySign031Row2 geometryUnitLower=geometrySign031Bound2 ∧
    denseMass geometrySign031Row2 geometryUnitBasisMass=geometrySign031Mass2 := by decide +kernel
theorem geometrySign031Row3_checked : geometrySign031Row3.length=126 ∧
    denseBounds geometrySign031Row3 geometryUnitLower=geometrySign031Bound3 ∧
    denseMass geometrySign031Row3 geometryUnitBasisMass=geometrySign031Mass3 := by decide +kernel
theorem geometrySign031Row4_checked : geometrySign031Row4.length=126 ∧
    denseBounds geometrySign031Row4 geometryUnitLower=geometrySign031Bound4 ∧
    denseMass geometrySign031Row4 geometryUnitBasisMass=geometrySign031Mass4 := by decide +kernel
theorem geometrySign031Source_checked : densePolynomial geometrySign031Row0 geometryUnitBasis=geometrySign031Source := by decide +kernel
theorem geometrySign031Derivative0_checked : derivative geometrySign031Source 0=densePolynomial geometrySign031Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign031Derivative1_checked : derivative geometrySign031Source 1=densePolynomial geometrySign031Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign031Derivative2_checked : derivative geometrySign031Source 2=densePolynomial geometrySign031Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign031Derivative3_checked : derivative geometrySign031Source 3=densePolynomial geometrySign031Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign031Sign_checked : geometrySign031SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
