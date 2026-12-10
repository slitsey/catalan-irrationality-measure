module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign025Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign025Row0_checked : geometrySign025Row0.length=126 ∧
    denseBounds geometrySign025Row0 geometryUnitLower=geometrySign025Bound0 ∧
    denseMass geometrySign025Row0 geometryUnitBasisMass=geometrySign025Mass0 := by decide +kernel
theorem geometrySign025Row1_checked : geometrySign025Row1.length=126 ∧
    denseBounds geometrySign025Row1 geometryUnitLower=geometrySign025Bound1 ∧
    denseMass geometrySign025Row1 geometryUnitBasisMass=geometrySign025Mass1 := by decide +kernel
theorem geometrySign025Row2_checked : geometrySign025Row2.length=126 ∧
    denseBounds geometrySign025Row2 geometryUnitLower=geometrySign025Bound2 ∧
    denseMass geometrySign025Row2 geometryUnitBasisMass=geometrySign025Mass2 := by decide +kernel
theorem geometrySign025Row3_checked : geometrySign025Row3.length=126 ∧
    denseBounds geometrySign025Row3 geometryUnitLower=geometrySign025Bound3 ∧
    denseMass geometrySign025Row3 geometryUnitBasisMass=geometrySign025Mass3 := by decide +kernel
theorem geometrySign025Row4_checked : geometrySign025Row4.length=126 ∧
    denseBounds geometrySign025Row4 geometryUnitLower=geometrySign025Bound4 ∧
    denseMass geometrySign025Row4 geometryUnitBasisMass=geometrySign025Mass4 := by decide +kernel
theorem geometrySign025Source_checked : densePolynomial geometrySign025Row0 geometryUnitBasis=geometrySign025Source := by decide +kernel
theorem geometrySign025Derivative0_checked : derivative geometrySign025Source 0=densePolynomial geometrySign025Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign025Derivative1_checked : derivative geometrySign025Source 1=densePolynomial geometrySign025Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign025Derivative2_checked : derivative geometrySign025Source 2=densePolynomial geometrySign025Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign025Derivative3_checked : derivative geometrySign025Source 3=densePolynomial geometrySign025Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign025Sign_checked : geometrySign025SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
