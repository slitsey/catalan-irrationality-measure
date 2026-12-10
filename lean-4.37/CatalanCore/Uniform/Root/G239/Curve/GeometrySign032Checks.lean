module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign032Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign032Row0_checked : geometrySign032Row0.length=126 ∧
    denseBounds geometrySign032Row0 geometryUnitLower=geometrySign032Bound0 ∧
    denseMass geometrySign032Row0 geometryUnitBasisMass=geometrySign032Mass0 := by decide +kernel
theorem geometrySign032Row1_checked : geometrySign032Row1.length=126 ∧
    denseBounds geometrySign032Row1 geometryUnitLower=geometrySign032Bound1 ∧
    denseMass geometrySign032Row1 geometryUnitBasisMass=geometrySign032Mass1 := by decide +kernel
theorem geometrySign032Row2_checked : geometrySign032Row2.length=126 ∧
    denseBounds geometrySign032Row2 geometryUnitLower=geometrySign032Bound2 ∧
    denseMass geometrySign032Row2 geometryUnitBasisMass=geometrySign032Mass2 := by decide +kernel
theorem geometrySign032Row3_checked : geometrySign032Row3.length=126 ∧
    denseBounds geometrySign032Row3 geometryUnitLower=geometrySign032Bound3 ∧
    denseMass geometrySign032Row3 geometryUnitBasisMass=geometrySign032Mass3 := by decide +kernel
theorem geometrySign032Row4_checked : geometrySign032Row4.length=126 ∧
    denseBounds geometrySign032Row4 geometryUnitLower=geometrySign032Bound4 ∧
    denseMass geometrySign032Row4 geometryUnitBasisMass=geometrySign032Mass4 := by decide +kernel
theorem geometrySign032Source_checked : densePolynomial geometrySign032Row0 geometryUnitBasis=geometrySign032Source := by decide +kernel
theorem geometrySign032Derivative0_checked : derivative geometrySign032Source 0=densePolynomial geometrySign032Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign032Derivative1_checked : derivative geometrySign032Source 1=densePolynomial geometrySign032Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign032Derivative2_checked : derivative geometrySign032Source 2=densePolynomial geometrySign032Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign032Derivative3_checked : derivative geometrySign032Source 3=densePolynomial geometrySign032Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign032Sign_checked : geometrySign032SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
