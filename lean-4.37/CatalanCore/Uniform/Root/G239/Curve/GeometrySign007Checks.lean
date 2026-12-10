module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign007Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign007Row0_checked : geometrySign007Row0.length=126 ∧
    denseBounds geometrySign007Row0 geometryUnitLower=geometrySign007Bound0 ∧
    denseMass geometrySign007Row0 geometryUnitBasisMass=geometrySign007Mass0 := by decide +kernel
theorem geometrySign007Row1_checked : geometrySign007Row1.length=126 ∧
    denseBounds geometrySign007Row1 geometryUnitLower=geometrySign007Bound1 ∧
    denseMass geometrySign007Row1 geometryUnitBasisMass=geometrySign007Mass1 := by decide +kernel
theorem geometrySign007Row2_checked : geometrySign007Row2.length=126 ∧
    denseBounds geometrySign007Row2 geometryUnitLower=geometrySign007Bound2 ∧
    denseMass geometrySign007Row2 geometryUnitBasisMass=geometrySign007Mass2 := by decide +kernel
theorem geometrySign007Row3_checked : geometrySign007Row3.length=126 ∧
    denseBounds geometrySign007Row3 geometryUnitLower=geometrySign007Bound3 ∧
    denseMass geometrySign007Row3 geometryUnitBasisMass=geometrySign007Mass3 := by decide +kernel
theorem geometrySign007Row4_checked : geometrySign007Row4.length=126 ∧
    denseBounds geometrySign007Row4 geometryUnitLower=geometrySign007Bound4 ∧
    denseMass geometrySign007Row4 geometryUnitBasisMass=geometrySign007Mass4 := by decide +kernel
theorem geometrySign007Source_checked : densePolynomial geometrySign007Row0 geometryUnitBasis=geometrySign007Source := by decide +kernel
theorem geometrySign007Derivative0_checked : derivative geometrySign007Source 0=densePolynomial geometrySign007Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign007Derivative1_checked : derivative geometrySign007Source 1=densePolynomial geometrySign007Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign007Derivative2_checked : derivative geometrySign007Source 2=densePolynomial geometrySign007Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign007Derivative3_checked : derivative geometrySign007Source 3=densePolynomial geometrySign007Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign007Sign_checked : geometrySign007SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
