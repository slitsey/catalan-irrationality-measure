module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign034Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign034Row0_checked : geometrySign034Row0.length=126 ∧
    denseBounds geometrySign034Row0 geometryUnitLower=geometrySign034Bound0 ∧
    denseMass geometrySign034Row0 geometryUnitBasisMass=geometrySign034Mass0 := by decide +kernel
theorem geometrySign034Row1_checked : geometrySign034Row1.length=126 ∧
    denseBounds geometrySign034Row1 geometryUnitLower=geometrySign034Bound1 ∧
    denseMass geometrySign034Row1 geometryUnitBasisMass=geometrySign034Mass1 := by decide +kernel
theorem geometrySign034Row2_checked : geometrySign034Row2.length=126 ∧
    denseBounds geometrySign034Row2 geometryUnitLower=geometrySign034Bound2 ∧
    denseMass geometrySign034Row2 geometryUnitBasisMass=geometrySign034Mass2 := by decide +kernel
theorem geometrySign034Row3_checked : geometrySign034Row3.length=126 ∧
    denseBounds geometrySign034Row3 geometryUnitLower=geometrySign034Bound3 ∧
    denseMass geometrySign034Row3 geometryUnitBasisMass=geometrySign034Mass3 := by decide +kernel
theorem geometrySign034Row4_checked : geometrySign034Row4.length=126 ∧
    denseBounds geometrySign034Row4 geometryUnitLower=geometrySign034Bound4 ∧
    denseMass geometrySign034Row4 geometryUnitBasisMass=geometrySign034Mass4 := by decide +kernel
theorem geometrySign034Source_checked : densePolynomial geometrySign034Row0 geometryUnitBasis=geometrySign034Source := by decide +kernel
theorem geometrySign034Derivative0_checked : derivative geometrySign034Source 0=densePolynomial geometrySign034Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign034Derivative1_checked : derivative geometrySign034Source 1=densePolynomial geometrySign034Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign034Derivative2_checked : derivative geometrySign034Source 2=densePolynomial geometrySign034Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign034Derivative3_checked : derivative geometrySign034Source 3=densePolynomial geometrySign034Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign034Sign_checked : geometrySign034SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
