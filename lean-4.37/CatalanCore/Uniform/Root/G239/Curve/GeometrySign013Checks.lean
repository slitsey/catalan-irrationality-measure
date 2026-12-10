module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign013Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign013Row0_checked : geometrySign013Row0.length=126 ∧
    denseBounds geometrySign013Row0 geometryUnitLower=geometrySign013Bound0 ∧
    denseMass geometrySign013Row0 geometryUnitBasisMass=geometrySign013Mass0 := by decide +kernel
theorem geometrySign013Row1_checked : geometrySign013Row1.length=126 ∧
    denseBounds geometrySign013Row1 geometryUnitLower=geometrySign013Bound1 ∧
    denseMass geometrySign013Row1 geometryUnitBasisMass=geometrySign013Mass1 := by decide +kernel
theorem geometrySign013Row2_checked : geometrySign013Row2.length=126 ∧
    denseBounds geometrySign013Row2 geometryUnitLower=geometrySign013Bound2 ∧
    denseMass geometrySign013Row2 geometryUnitBasisMass=geometrySign013Mass2 := by decide +kernel
theorem geometrySign013Row3_checked : geometrySign013Row3.length=126 ∧
    denseBounds geometrySign013Row3 geometryUnitLower=geometrySign013Bound3 ∧
    denseMass geometrySign013Row3 geometryUnitBasisMass=geometrySign013Mass3 := by decide +kernel
theorem geometrySign013Row4_checked : geometrySign013Row4.length=126 ∧
    denseBounds geometrySign013Row4 geometryUnitLower=geometrySign013Bound4 ∧
    denseMass geometrySign013Row4 geometryUnitBasisMass=geometrySign013Mass4 := by decide +kernel
theorem geometrySign013Source_checked : densePolynomial geometrySign013Row0 geometryUnitBasis=geometrySign013Source := by decide +kernel
theorem geometrySign013Derivative0_checked : derivative geometrySign013Source 0=densePolynomial geometrySign013Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign013Derivative1_checked : derivative geometrySign013Source 1=densePolynomial geometrySign013Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign013Derivative2_checked : derivative geometrySign013Source 2=densePolynomial geometrySign013Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign013Derivative3_checked : derivative geometrySign013Source 3=densePolynomial geometrySign013Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign013Sign_checked : geometrySign013SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
