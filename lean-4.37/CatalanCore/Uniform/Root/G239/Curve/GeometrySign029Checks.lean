module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign029Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign029Row0_checked : geometrySign029Row0.length=126 ∧
    denseBounds geometrySign029Row0 geometryUnitLower=geometrySign029Bound0 ∧
    denseMass geometrySign029Row0 geometryUnitBasisMass=geometrySign029Mass0 := by decide +kernel
theorem geometrySign029Row1_checked : geometrySign029Row1.length=126 ∧
    denseBounds geometrySign029Row1 geometryUnitLower=geometrySign029Bound1 ∧
    denseMass geometrySign029Row1 geometryUnitBasisMass=geometrySign029Mass1 := by decide +kernel
theorem geometrySign029Row2_checked : geometrySign029Row2.length=126 ∧
    denseBounds geometrySign029Row2 geometryUnitLower=geometrySign029Bound2 ∧
    denseMass geometrySign029Row2 geometryUnitBasisMass=geometrySign029Mass2 := by decide +kernel
theorem geometrySign029Row3_checked : geometrySign029Row3.length=126 ∧
    denseBounds geometrySign029Row3 geometryUnitLower=geometrySign029Bound3 ∧
    denseMass geometrySign029Row3 geometryUnitBasisMass=geometrySign029Mass3 := by decide +kernel
theorem geometrySign029Row4_checked : geometrySign029Row4.length=126 ∧
    denseBounds geometrySign029Row4 geometryUnitLower=geometrySign029Bound4 ∧
    denseMass geometrySign029Row4 geometryUnitBasisMass=geometrySign029Mass4 := by decide +kernel
theorem geometrySign029Source_checked : densePolynomial geometrySign029Row0 geometryUnitBasis=geometrySign029Source := by decide +kernel
theorem geometrySign029Derivative0_checked : derivative geometrySign029Source 0=densePolynomial geometrySign029Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign029Derivative1_checked : derivative geometrySign029Source 1=densePolynomial geometrySign029Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign029Derivative2_checked : derivative geometrySign029Source 2=densePolynomial geometrySign029Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign029Derivative3_checked : derivative geometrySign029Source 3=densePolynomial geometrySign029Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign029Sign_checked : geometrySign029SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
