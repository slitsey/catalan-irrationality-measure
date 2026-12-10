module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign017Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign017Row0_checked : geometrySign017Row0.length=126 ∧
    denseBounds geometrySign017Row0 geometryUnitLower=geometrySign017Bound0 ∧
    denseMass geometrySign017Row0 geometryUnitBasisMass=geometrySign017Mass0 := by decide +kernel
theorem geometrySign017Row1_checked : geometrySign017Row1.length=126 ∧
    denseBounds geometrySign017Row1 geometryUnitLower=geometrySign017Bound1 ∧
    denseMass geometrySign017Row1 geometryUnitBasisMass=geometrySign017Mass1 := by decide +kernel
theorem geometrySign017Row2_checked : geometrySign017Row2.length=126 ∧
    denseBounds geometrySign017Row2 geometryUnitLower=geometrySign017Bound2 ∧
    denseMass geometrySign017Row2 geometryUnitBasisMass=geometrySign017Mass2 := by decide +kernel
theorem geometrySign017Row3_checked : geometrySign017Row3.length=126 ∧
    denseBounds geometrySign017Row3 geometryUnitLower=geometrySign017Bound3 ∧
    denseMass geometrySign017Row3 geometryUnitBasisMass=geometrySign017Mass3 := by decide +kernel
theorem geometrySign017Row4_checked : geometrySign017Row4.length=126 ∧
    denseBounds geometrySign017Row4 geometryUnitLower=geometrySign017Bound4 ∧
    denseMass geometrySign017Row4 geometryUnitBasisMass=geometrySign017Mass4 := by decide +kernel
theorem geometrySign017Source_checked : densePolynomial geometrySign017Row0 geometryUnitBasis=geometrySign017Source := by decide +kernel
theorem geometrySign017Derivative0_checked : derivative geometrySign017Source 0=densePolynomial geometrySign017Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign017Derivative1_checked : derivative geometrySign017Source 1=densePolynomial geometrySign017Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign017Derivative2_checked : derivative geometrySign017Source 2=densePolynomial geometrySign017Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign017Derivative3_checked : derivative geometrySign017Source 3=densePolynomial geometrySign017Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign017Sign_checked : geometrySign017SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
