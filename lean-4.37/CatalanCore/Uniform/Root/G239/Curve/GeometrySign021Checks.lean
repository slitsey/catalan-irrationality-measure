module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign021Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign021Row0_checked : geometrySign021Row0.length=126 ∧
    denseBounds geometrySign021Row0 geometryUnitLower=geometrySign021Bound0 ∧
    denseMass geometrySign021Row0 geometryUnitBasisMass=geometrySign021Mass0 := by decide +kernel
theorem geometrySign021Row1_checked : geometrySign021Row1.length=126 ∧
    denseBounds geometrySign021Row1 geometryUnitLower=geometrySign021Bound1 ∧
    denseMass geometrySign021Row1 geometryUnitBasisMass=geometrySign021Mass1 := by decide +kernel
theorem geometrySign021Row2_checked : geometrySign021Row2.length=126 ∧
    denseBounds geometrySign021Row2 geometryUnitLower=geometrySign021Bound2 ∧
    denseMass geometrySign021Row2 geometryUnitBasisMass=geometrySign021Mass2 := by decide +kernel
theorem geometrySign021Row3_checked : geometrySign021Row3.length=126 ∧
    denseBounds geometrySign021Row3 geometryUnitLower=geometrySign021Bound3 ∧
    denseMass geometrySign021Row3 geometryUnitBasisMass=geometrySign021Mass3 := by decide +kernel
theorem geometrySign021Row4_checked : geometrySign021Row4.length=126 ∧
    denseBounds geometrySign021Row4 geometryUnitLower=geometrySign021Bound4 ∧
    denseMass geometrySign021Row4 geometryUnitBasisMass=geometrySign021Mass4 := by decide +kernel
theorem geometrySign021Source_checked : densePolynomial geometrySign021Row0 geometryUnitBasis=geometrySign021Source := by decide +kernel
theorem geometrySign021Derivative0_checked : derivative geometrySign021Source 0=densePolynomial geometrySign021Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign021Derivative1_checked : derivative geometrySign021Source 1=densePolynomial geometrySign021Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign021Derivative2_checked : derivative geometrySign021Source 2=densePolynomial geometrySign021Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign021Derivative3_checked : derivative geometrySign021Source 3=densePolynomial geometrySign021Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign021Sign_checked : geometrySign021SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
