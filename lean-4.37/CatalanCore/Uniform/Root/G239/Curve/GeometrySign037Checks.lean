module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign037Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign037Row0_checked : geometrySign037Row0.length=126 ∧
    denseBounds geometrySign037Row0 geometryUnitLower=geometrySign037Bound0 ∧
    denseMass geometrySign037Row0 geometryUnitBasisMass=geometrySign037Mass0 := by decide +kernel
theorem geometrySign037Row1_checked : geometrySign037Row1.length=126 ∧
    denseBounds geometrySign037Row1 geometryUnitLower=geometrySign037Bound1 ∧
    denseMass geometrySign037Row1 geometryUnitBasisMass=geometrySign037Mass1 := by decide +kernel
theorem geometrySign037Row2_checked : geometrySign037Row2.length=126 ∧
    denseBounds geometrySign037Row2 geometryUnitLower=geometrySign037Bound2 ∧
    denseMass geometrySign037Row2 geometryUnitBasisMass=geometrySign037Mass2 := by decide +kernel
theorem geometrySign037Row3_checked : geometrySign037Row3.length=126 ∧
    denseBounds geometrySign037Row3 geometryUnitLower=geometrySign037Bound3 ∧
    denseMass geometrySign037Row3 geometryUnitBasisMass=geometrySign037Mass3 := by decide +kernel
theorem geometrySign037Row4_checked : geometrySign037Row4.length=126 ∧
    denseBounds geometrySign037Row4 geometryUnitLower=geometrySign037Bound4 ∧
    denseMass geometrySign037Row4 geometryUnitBasisMass=geometrySign037Mass4 := by decide +kernel
theorem geometrySign037Source_checked : densePolynomial geometrySign037Row0 geometryUnitBasis=geometrySign037Source := by decide +kernel
theorem geometrySign037Derivative0_checked : derivative geometrySign037Source 0=densePolynomial geometrySign037Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign037Derivative1_checked : derivative geometrySign037Source 1=densePolynomial geometrySign037Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign037Derivative2_checked : derivative geometrySign037Source 2=densePolynomial geometrySign037Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign037Derivative3_checked : derivative geometrySign037Source 3=densePolynomial geometrySign037Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign037Sign_checked : geometrySign037SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
