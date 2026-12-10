module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign001Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign001Row0_checked : geometrySign001Row0.length=126 ∧
    denseBounds geometrySign001Row0 geometryUnitLower=geometrySign001Bound0 ∧
    denseMass geometrySign001Row0 geometryUnitBasisMass=geometrySign001Mass0 := by decide +kernel
theorem geometrySign001Row1_checked : geometrySign001Row1.length=126 ∧
    denseBounds geometrySign001Row1 geometryUnitLower=geometrySign001Bound1 ∧
    denseMass geometrySign001Row1 geometryUnitBasisMass=geometrySign001Mass1 := by decide +kernel
theorem geometrySign001Row2_checked : geometrySign001Row2.length=126 ∧
    denseBounds geometrySign001Row2 geometryUnitLower=geometrySign001Bound2 ∧
    denseMass geometrySign001Row2 geometryUnitBasisMass=geometrySign001Mass2 := by decide +kernel
theorem geometrySign001Row3_checked : geometrySign001Row3.length=126 ∧
    denseBounds geometrySign001Row3 geometryUnitLower=geometrySign001Bound3 ∧
    denseMass geometrySign001Row3 geometryUnitBasisMass=geometrySign001Mass3 := by decide +kernel
theorem geometrySign001Row4_checked : geometrySign001Row4.length=126 ∧
    denseBounds geometrySign001Row4 geometryUnitLower=geometrySign001Bound4 ∧
    denseMass geometrySign001Row4 geometryUnitBasisMass=geometrySign001Mass4 := by decide +kernel
theorem geometrySign001Source_checked : densePolynomial geometrySign001Row0 geometryUnitBasis=geometrySign001Source := by decide +kernel
theorem geometrySign001Derivative0_checked : derivative geometrySign001Source 0=densePolynomial geometrySign001Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign001Derivative1_checked : derivative geometrySign001Source 1=densePolynomial geometrySign001Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign001Derivative2_checked : derivative geometrySign001Source 2=densePolynomial geometrySign001Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign001Derivative3_checked : derivative geometrySign001Source 3=densePolynomial geometrySign001Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign001Sign_checked : geometrySign001SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
