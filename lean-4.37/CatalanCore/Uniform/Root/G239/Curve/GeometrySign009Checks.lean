module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign009Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign009Row0_checked : geometrySign009Row0.length=126 ∧
    denseBounds geometrySign009Row0 geometryUnitLower=geometrySign009Bound0 ∧
    denseMass geometrySign009Row0 geometryUnitBasisMass=geometrySign009Mass0 := by decide +kernel
theorem geometrySign009Row1_checked : geometrySign009Row1.length=126 ∧
    denseBounds geometrySign009Row1 geometryUnitLower=geometrySign009Bound1 ∧
    denseMass geometrySign009Row1 geometryUnitBasisMass=geometrySign009Mass1 := by decide +kernel
theorem geometrySign009Row2_checked : geometrySign009Row2.length=126 ∧
    denseBounds geometrySign009Row2 geometryUnitLower=geometrySign009Bound2 ∧
    denseMass geometrySign009Row2 geometryUnitBasisMass=geometrySign009Mass2 := by decide +kernel
theorem geometrySign009Row3_checked : geometrySign009Row3.length=126 ∧
    denseBounds geometrySign009Row3 geometryUnitLower=geometrySign009Bound3 ∧
    denseMass geometrySign009Row3 geometryUnitBasisMass=geometrySign009Mass3 := by decide +kernel
theorem geometrySign009Row4_checked : geometrySign009Row4.length=126 ∧
    denseBounds geometrySign009Row4 geometryUnitLower=geometrySign009Bound4 ∧
    denseMass geometrySign009Row4 geometryUnitBasisMass=geometrySign009Mass4 := by decide +kernel
theorem geometrySign009Source_checked : densePolynomial geometrySign009Row0 geometryUnitBasis=geometrySign009Source := by decide +kernel
theorem geometrySign009Derivative0_checked : derivative geometrySign009Source 0=densePolynomial geometrySign009Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign009Derivative1_checked : derivative geometrySign009Source 1=densePolynomial geometrySign009Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign009Derivative2_checked : derivative geometrySign009Source 2=densePolynomial geometrySign009Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign009Derivative3_checked : derivative geometrySign009Source 3=densePolynomial geometrySign009Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign009Sign_checked : geometrySign009SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
