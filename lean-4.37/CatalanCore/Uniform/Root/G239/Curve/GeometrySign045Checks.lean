module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign045Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign045Row0_checked : geometrySign045Row0.length=126 ∧
    denseBounds geometrySign045Row0 geometryUnitLower=geometrySign045Bound0 ∧
    denseMass geometrySign045Row0 geometryUnitBasisMass=geometrySign045Mass0 := by decide +kernel
theorem geometrySign045Row1_checked : geometrySign045Row1.length=126 ∧
    denseBounds geometrySign045Row1 geometryUnitLower=geometrySign045Bound1 ∧
    denseMass geometrySign045Row1 geometryUnitBasisMass=geometrySign045Mass1 := by decide +kernel
theorem geometrySign045Row2_checked : geometrySign045Row2.length=126 ∧
    denseBounds geometrySign045Row2 geometryUnitLower=geometrySign045Bound2 ∧
    denseMass geometrySign045Row2 geometryUnitBasisMass=geometrySign045Mass2 := by decide +kernel
theorem geometrySign045Row3_checked : geometrySign045Row3.length=126 ∧
    denseBounds geometrySign045Row3 geometryUnitLower=geometrySign045Bound3 ∧
    denseMass geometrySign045Row3 geometryUnitBasisMass=geometrySign045Mass3 := by decide +kernel
theorem geometrySign045Row4_checked : geometrySign045Row4.length=126 ∧
    denseBounds geometrySign045Row4 geometryUnitLower=geometrySign045Bound4 ∧
    denseMass geometrySign045Row4 geometryUnitBasisMass=geometrySign045Mass4 := by decide +kernel
theorem geometrySign045Source_checked : densePolynomial geometrySign045Row0 geometryUnitBasis=geometrySign045Source := by decide +kernel
theorem geometrySign045Derivative0_checked : derivative geometrySign045Source 0=densePolynomial geometrySign045Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign045Derivative1_checked : derivative geometrySign045Source 1=densePolynomial geometrySign045Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign045Derivative2_checked : derivative geometrySign045Source 2=densePolynomial geometrySign045Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign045Derivative3_checked : derivative geometrySign045Source 3=densePolynomial geometrySign045Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign045Sign_checked : geometrySign045SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
