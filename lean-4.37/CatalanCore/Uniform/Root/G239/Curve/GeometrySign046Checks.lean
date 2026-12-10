module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign046Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign046Row0_checked : geometrySign046Row0.length=126 ∧
    denseBounds geometrySign046Row0 geometryUnitLower=geometrySign046Bound0 ∧
    denseMass geometrySign046Row0 geometryUnitBasisMass=geometrySign046Mass0 := by decide +kernel
theorem geometrySign046Row1_checked : geometrySign046Row1.length=126 ∧
    denseBounds geometrySign046Row1 geometryUnitLower=geometrySign046Bound1 ∧
    denseMass geometrySign046Row1 geometryUnitBasisMass=geometrySign046Mass1 := by decide +kernel
theorem geometrySign046Row2_checked : geometrySign046Row2.length=126 ∧
    denseBounds geometrySign046Row2 geometryUnitLower=geometrySign046Bound2 ∧
    denseMass geometrySign046Row2 geometryUnitBasisMass=geometrySign046Mass2 := by decide +kernel
theorem geometrySign046Row3_checked : geometrySign046Row3.length=126 ∧
    denseBounds geometrySign046Row3 geometryUnitLower=geometrySign046Bound3 ∧
    denseMass geometrySign046Row3 geometryUnitBasisMass=geometrySign046Mass3 := by decide +kernel
theorem geometrySign046Row4_checked : geometrySign046Row4.length=126 ∧
    denseBounds geometrySign046Row4 geometryUnitLower=geometrySign046Bound4 ∧
    denseMass geometrySign046Row4 geometryUnitBasisMass=geometrySign046Mass4 := by decide +kernel
theorem geometrySign046Source_checked : densePolynomial geometrySign046Row0 geometryUnitBasis=geometrySign046Source := by decide +kernel
theorem geometrySign046Derivative0_checked : derivative geometrySign046Source 0=densePolynomial geometrySign046Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign046Derivative1_checked : derivative geometrySign046Source 1=densePolynomial geometrySign046Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign046Derivative2_checked : derivative geometrySign046Source 2=densePolynomial geometrySign046Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign046Derivative3_checked : derivative geometrySign046Source 3=densePolynomial geometrySign046Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign046Sign_checked : geometrySign046SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
