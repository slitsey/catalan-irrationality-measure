module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign020Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign020Row0_checked : geometrySign020Row0.length=126 ∧
    denseBounds geometrySign020Row0 geometryUnitLower=geometrySign020Bound0 ∧
    denseMass geometrySign020Row0 geometryUnitBasisMass=geometrySign020Mass0 := by decide +kernel
theorem geometrySign020Row1_checked : geometrySign020Row1.length=126 ∧
    denseBounds geometrySign020Row1 geometryUnitLower=geometrySign020Bound1 ∧
    denseMass geometrySign020Row1 geometryUnitBasisMass=geometrySign020Mass1 := by decide +kernel
theorem geometrySign020Row2_checked : geometrySign020Row2.length=126 ∧
    denseBounds geometrySign020Row2 geometryUnitLower=geometrySign020Bound2 ∧
    denseMass geometrySign020Row2 geometryUnitBasisMass=geometrySign020Mass2 := by decide +kernel
theorem geometrySign020Row3_checked : geometrySign020Row3.length=126 ∧
    denseBounds geometrySign020Row3 geometryUnitLower=geometrySign020Bound3 ∧
    denseMass geometrySign020Row3 geometryUnitBasisMass=geometrySign020Mass3 := by decide +kernel
theorem geometrySign020Row4_checked : geometrySign020Row4.length=126 ∧
    denseBounds geometrySign020Row4 geometryUnitLower=geometrySign020Bound4 ∧
    denseMass geometrySign020Row4 geometryUnitBasisMass=geometrySign020Mass4 := by decide +kernel
theorem geometrySign020Source_checked : densePolynomial geometrySign020Row0 geometryUnitBasis=geometrySign020Source := by decide +kernel
theorem geometrySign020Derivative0_checked : derivative geometrySign020Source 0=densePolynomial geometrySign020Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign020Derivative1_checked : derivative geometrySign020Source 1=densePolynomial geometrySign020Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign020Derivative2_checked : derivative geometrySign020Source 2=densePolynomial geometrySign020Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign020Derivative3_checked : derivative geometrySign020Source 3=densePolynomial geometrySign020Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign020Sign_checked : geometrySign020SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
