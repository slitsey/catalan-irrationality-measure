module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign003Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign003Row0_checked : geometrySign003Row0.length=126 ∧
    denseBounds geometrySign003Row0 geometryUnitLower=geometrySign003Bound0 ∧
    denseMass geometrySign003Row0 geometryUnitBasisMass=geometrySign003Mass0 := by decide +kernel
theorem geometrySign003Row1_checked : geometrySign003Row1.length=126 ∧
    denseBounds geometrySign003Row1 geometryUnitLower=geometrySign003Bound1 ∧
    denseMass geometrySign003Row1 geometryUnitBasisMass=geometrySign003Mass1 := by decide +kernel
theorem geometrySign003Row2_checked : geometrySign003Row2.length=126 ∧
    denseBounds geometrySign003Row2 geometryUnitLower=geometrySign003Bound2 ∧
    denseMass geometrySign003Row2 geometryUnitBasisMass=geometrySign003Mass2 := by decide +kernel
theorem geometrySign003Row3_checked : geometrySign003Row3.length=126 ∧
    denseBounds geometrySign003Row3 geometryUnitLower=geometrySign003Bound3 ∧
    denseMass geometrySign003Row3 geometryUnitBasisMass=geometrySign003Mass3 := by decide +kernel
theorem geometrySign003Row4_checked : geometrySign003Row4.length=126 ∧
    denseBounds geometrySign003Row4 geometryUnitLower=geometrySign003Bound4 ∧
    denseMass geometrySign003Row4 geometryUnitBasisMass=geometrySign003Mass4 := by decide +kernel
theorem geometrySign003Source_checked : densePolynomial geometrySign003Row0 geometryUnitBasis=geometrySign003Source := by decide +kernel
theorem geometrySign003Derivative0_checked : derivative geometrySign003Source 0=densePolynomial geometrySign003Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign003Derivative1_checked : derivative geometrySign003Source 1=densePolynomial geometrySign003Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign003Derivative2_checked : derivative geometrySign003Source 2=densePolynomial geometrySign003Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign003Derivative3_checked : derivative geometrySign003Source 3=densePolynomial geometrySign003Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign003Sign_checked : geometrySign003SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
