module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign042Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign042Row0_checked : geometrySign042Row0.length=126 ∧
    denseBounds geometrySign042Row0 geometryUnitLower=geometrySign042Bound0 ∧
    denseMass geometrySign042Row0 geometryUnitBasisMass=geometrySign042Mass0 := by decide +kernel
theorem geometrySign042Row1_checked : geometrySign042Row1.length=126 ∧
    denseBounds geometrySign042Row1 geometryUnitLower=geometrySign042Bound1 ∧
    denseMass geometrySign042Row1 geometryUnitBasisMass=geometrySign042Mass1 := by decide +kernel
theorem geometrySign042Row2_checked : geometrySign042Row2.length=126 ∧
    denseBounds geometrySign042Row2 geometryUnitLower=geometrySign042Bound2 ∧
    denseMass geometrySign042Row2 geometryUnitBasisMass=geometrySign042Mass2 := by decide +kernel
theorem geometrySign042Row3_checked : geometrySign042Row3.length=126 ∧
    denseBounds geometrySign042Row3 geometryUnitLower=geometrySign042Bound3 ∧
    denseMass geometrySign042Row3 geometryUnitBasisMass=geometrySign042Mass3 := by decide +kernel
theorem geometrySign042Row4_checked : geometrySign042Row4.length=126 ∧
    denseBounds geometrySign042Row4 geometryUnitLower=geometrySign042Bound4 ∧
    denseMass geometrySign042Row4 geometryUnitBasisMass=geometrySign042Mass4 := by decide +kernel
theorem geometrySign042Source_checked : densePolynomial geometrySign042Row0 geometryUnitBasis=geometrySign042Source := by decide +kernel
theorem geometrySign042Derivative0_checked : derivative geometrySign042Source 0=densePolynomial geometrySign042Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign042Derivative1_checked : derivative geometrySign042Source 1=densePolynomial geometrySign042Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign042Derivative2_checked : derivative geometrySign042Source 2=densePolynomial geometrySign042Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign042Derivative3_checked : derivative geometrySign042Source 3=densePolynomial geometrySign042Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign042Sign_checked : geometrySign042SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
