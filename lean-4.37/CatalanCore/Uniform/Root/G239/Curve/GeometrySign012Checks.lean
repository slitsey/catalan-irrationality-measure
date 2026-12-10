module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign012Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign012Row0_checked : geometrySign012Row0.length=126 ∧
    denseBounds geometrySign012Row0 geometryUnitLower=geometrySign012Bound0 ∧
    denseMass geometrySign012Row0 geometryUnitBasisMass=geometrySign012Mass0 := by decide +kernel
theorem geometrySign012Row1_checked : geometrySign012Row1.length=126 ∧
    denseBounds geometrySign012Row1 geometryUnitLower=geometrySign012Bound1 ∧
    denseMass geometrySign012Row1 geometryUnitBasisMass=geometrySign012Mass1 := by decide +kernel
theorem geometrySign012Row2_checked : geometrySign012Row2.length=126 ∧
    denseBounds geometrySign012Row2 geometryUnitLower=geometrySign012Bound2 ∧
    denseMass geometrySign012Row2 geometryUnitBasisMass=geometrySign012Mass2 := by decide +kernel
theorem geometrySign012Row3_checked : geometrySign012Row3.length=126 ∧
    denseBounds geometrySign012Row3 geometryUnitLower=geometrySign012Bound3 ∧
    denseMass geometrySign012Row3 geometryUnitBasisMass=geometrySign012Mass3 := by decide +kernel
theorem geometrySign012Row4_checked : geometrySign012Row4.length=126 ∧
    denseBounds geometrySign012Row4 geometryUnitLower=geometrySign012Bound4 ∧
    denseMass geometrySign012Row4 geometryUnitBasisMass=geometrySign012Mass4 := by decide +kernel
theorem geometrySign012Source_checked : densePolynomial geometrySign012Row0 geometryUnitBasis=geometrySign012Source := by decide +kernel
theorem geometrySign012Derivative0_checked : derivative geometrySign012Source 0=densePolynomial geometrySign012Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign012Derivative1_checked : derivative geometrySign012Source 1=densePolynomial geometrySign012Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign012Derivative2_checked : derivative geometrySign012Source 2=densePolynomial geometrySign012Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign012Derivative3_checked : derivative geometrySign012Source 3=densePolynomial geometrySign012Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign012Sign_checked : geometrySign012SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
