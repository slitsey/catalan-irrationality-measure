module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign047Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign047Row0_checked : geometrySign047Row0.length=126 ∧
    denseBounds geometrySign047Row0 geometryUnitLower=geometrySign047Bound0 ∧
    denseMass geometrySign047Row0 geometryUnitBasisMass=geometrySign047Mass0 := by decide +kernel
theorem geometrySign047Row1_checked : geometrySign047Row1.length=126 ∧
    denseBounds geometrySign047Row1 geometryUnitLower=geometrySign047Bound1 ∧
    denseMass geometrySign047Row1 geometryUnitBasisMass=geometrySign047Mass1 := by decide +kernel
theorem geometrySign047Row2_checked : geometrySign047Row2.length=126 ∧
    denseBounds geometrySign047Row2 geometryUnitLower=geometrySign047Bound2 ∧
    denseMass geometrySign047Row2 geometryUnitBasisMass=geometrySign047Mass2 := by decide +kernel
theorem geometrySign047Row3_checked : geometrySign047Row3.length=126 ∧
    denseBounds geometrySign047Row3 geometryUnitLower=geometrySign047Bound3 ∧
    denseMass geometrySign047Row3 geometryUnitBasisMass=geometrySign047Mass3 := by decide +kernel
theorem geometrySign047Row4_checked : geometrySign047Row4.length=126 ∧
    denseBounds geometrySign047Row4 geometryUnitLower=geometrySign047Bound4 ∧
    denseMass geometrySign047Row4 geometryUnitBasisMass=geometrySign047Mass4 := by decide +kernel
theorem geometrySign047Source_checked : densePolynomial geometrySign047Row0 geometryUnitBasis=geometrySign047Source := by decide +kernel
theorem geometrySign047Derivative0_checked : derivative geometrySign047Source 0=densePolynomial geometrySign047Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign047Derivative1_checked : derivative geometrySign047Source 1=densePolynomial geometrySign047Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign047Derivative2_checked : derivative geometrySign047Source 2=densePolynomial geometrySign047Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign047Derivative3_checked : derivative geometrySign047Source 3=densePolynomial geometrySign047Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign047Sign_checked : geometrySign047SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
