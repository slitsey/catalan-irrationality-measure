module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign008Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign008Row0_checked : geometrySign008Row0.length=126 ∧
    denseBounds geometrySign008Row0 geometryUnitLower=geometrySign008Bound0 ∧
    denseMass geometrySign008Row0 geometryUnitBasisMass=geometrySign008Mass0 := by decide +kernel
theorem geometrySign008Row1_checked : geometrySign008Row1.length=126 ∧
    denseBounds geometrySign008Row1 geometryUnitLower=geometrySign008Bound1 ∧
    denseMass geometrySign008Row1 geometryUnitBasisMass=geometrySign008Mass1 := by decide +kernel
theorem geometrySign008Row2_checked : geometrySign008Row2.length=126 ∧
    denseBounds geometrySign008Row2 geometryUnitLower=geometrySign008Bound2 ∧
    denseMass geometrySign008Row2 geometryUnitBasisMass=geometrySign008Mass2 := by decide +kernel
theorem geometrySign008Row3_checked : geometrySign008Row3.length=126 ∧
    denseBounds geometrySign008Row3 geometryUnitLower=geometrySign008Bound3 ∧
    denseMass geometrySign008Row3 geometryUnitBasisMass=geometrySign008Mass3 := by decide +kernel
theorem geometrySign008Row4_checked : geometrySign008Row4.length=126 ∧
    denseBounds geometrySign008Row4 geometryUnitLower=geometrySign008Bound4 ∧
    denseMass geometrySign008Row4 geometryUnitBasisMass=geometrySign008Mass4 := by decide +kernel
theorem geometrySign008Source_checked : densePolynomial geometrySign008Row0 geometryUnitBasis=geometrySign008Source := by decide +kernel
theorem geometrySign008Derivative0_checked : derivative geometrySign008Source 0=densePolynomial geometrySign008Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign008Derivative1_checked : derivative geometrySign008Source 1=densePolynomial geometrySign008Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign008Derivative2_checked : derivative geometrySign008Source 2=densePolynomial geometrySign008Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign008Derivative3_checked : derivative geometrySign008Source 3=densePolynomial geometrySign008Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign008Sign_checked : geometrySign008SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
