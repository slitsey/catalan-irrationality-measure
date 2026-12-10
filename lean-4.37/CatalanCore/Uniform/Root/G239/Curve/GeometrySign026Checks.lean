module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign026Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign026Row0_checked : geometrySign026Row0.length=126 ∧
    denseBounds geometrySign026Row0 geometryUnitLower=geometrySign026Bound0 ∧
    denseMass geometrySign026Row0 geometryUnitBasisMass=geometrySign026Mass0 := by decide +kernel
theorem geometrySign026Row1_checked : geometrySign026Row1.length=126 ∧
    denseBounds geometrySign026Row1 geometryUnitLower=geometrySign026Bound1 ∧
    denseMass geometrySign026Row1 geometryUnitBasisMass=geometrySign026Mass1 := by decide +kernel
theorem geometrySign026Row2_checked : geometrySign026Row2.length=126 ∧
    denseBounds geometrySign026Row2 geometryUnitLower=geometrySign026Bound2 ∧
    denseMass geometrySign026Row2 geometryUnitBasisMass=geometrySign026Mass2 := by decide +kernel
theorem geometrySign026Row3_checked : geometrySign026Row3.length=126 ∧
    denseBounds geometrySign026Row3 geometryUnitLower=geometrySign026Bound3 ∧
    denseMass geometrySign026Row3 geometryUnitBasisMass=geometrySign026Mass3 := by decide +kernel
theorem geometrySign026Row4_checked : geometrySign026Row4.length=126 ∧
    denseBounds geometrySign026Row4 geometryUnitLower=geometrySign026Bound4 ∧
    denseMass geometrySign026Row4 geometryUnitBasisMass=geometrySign026Mass4 := by decide +kernel
theorem geometrySign026Source_checked : densePolynomial geometrySign026Row0 geometryUnitBasis=geometrySign026Source := by decide +kernel
theorem geometrySign026Derivative0_checked : derivative geometrySign026Source 0=densePolynomial geometrySign026Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign026Derivative1_checked : derivative geometrySign026Source 1=densePolynomial geometrySign026Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign026Derivative2_checked : derivative geometrySign026Source 2=densePolynomial geometrySign026Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign026Derivative3_checked : derivative geometrySign026Source 3=densePolynomial geometrySign026Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign026Sign_checked : geometrySign026SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
