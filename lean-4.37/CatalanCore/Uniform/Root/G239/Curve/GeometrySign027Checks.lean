module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign027Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign027Row0_checked : geometrySign027Row0.length=126 ∧
    denseBounds geometrySign027Row0 geometryUnitLower=geometrySign027Bound0 ∧
    denseMass geometrySign027Row0 geometryUnitBasisMass=geometrySign027Mass0 := by decide +kernel
theorem geometrySign027Row1_checked : geometrySign027Row1.length=126 ∧
    denseBounds geometrySign027Row1 geometryUnitLower=geometrySign027Bound1 ∧
    denseMass geometrySign027Row1 geometryUnitBasisMass=geometrySign027Mass1 := by decide +kernel
theorem geometrySign027Row2_checked : geometrySign027Row2.length=126 ∧
    denseBounds geometrySign027Row2 geometryUnitLower=geometrySign027Bound2 ∧
    denseMass geometrySign027Row2 geometryUnitBasisMass=geometrySign027Mass2 := by decide +kernel
theorem geometrySign027Row3_checked : geometrySign027Row3.length=126 ∧
    denseBounds geometrySign027Row3 geometryUnitLower=geometrySign027Bound3 ∧
    denseMass geometrySign027Row3 geometryUnitBasisMass=geometrySign027Mass3 := by decide +kernel
theorem geometrySign027Row4_checked : geometrySign027Row4.length=126 ∧
    denseBounds geometrySign027Row4 geometryUnitLower=geometrySign027Bound4 ∧
    denseMass geometrySign027Row4 geometryUnitBasisMass=geometrySign027Mass4 := by decide +kernel
theorem geometrySign027Source_checked : densePolynomial geometrySign027Row0 geometryUnitBasis=geometrySign027Source := by decide +kernel
theorem geometrySign027Derivative0_checked : derivative geometrySign027Source 0=densePolynomial geometrySign027Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign027Derivative1_checked : derivative geometrySign027Source 1=densePolynomial geometrySign027Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign027Derivative2_checked : derivative geometrySign027Source 2=densePolynomial geometrySign027Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign027Derivative3_checked : derivative geometrySign027Source 3=densePolynomial geometrySign027Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign027Sign_checked : geometrySign027SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
