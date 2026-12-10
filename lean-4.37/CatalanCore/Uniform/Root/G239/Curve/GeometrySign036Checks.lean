module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign036Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign036Row0_checked : geometrySign036Row0.length=126 ∧
    denseBounds geometrySign036Row0 geometryUnitLower=geometrySign036Bound0 ∧
    denseMass geometrySign036Row0 geometryUnitBasisMass=geometrySign036Mass0 := by decide +kernel
theorem geometrySign036Row1_checked : geometrySign036Row1.length=126 ∧
    denseBounds geometrySign036Row1 geometryUnitLower=geometrySign036Bound1 ∧
    denseMass geometrySign036Row1 geometryUnitBasisMass=geometrySign036Mass1 := by decide +kernel
theorem geometrySign036Row2_checked : geometrySign036Row2.length=126 ∧
    denseBounds geometrySign036Row2 geometryUnitLower=geometrySign036Bound2 ∧
    denseMass geometrySign036Row2 geometryUnitBasisMass=geometrySign036Mass2 := by decide +kernel
theorem geometrySign036Row3_checked : geometrySign036Row3.length=126 ∧
    denseBounds geometrySign036Row3 geometryUnitLower=geometrySign036Bound3 ∧
    denseMass geometrySign036Row3 geometryUnitBasisMass=geometrySign036Mass3 := by decide +kernel
theorem geometrySign036Row4_checked : geometrySign036Row4.length=126 ∧
    denseBounds geometrySign036Row4 geometryUnitLower=geometrySign036Bound4 ∧
    denseMass geometrySign036Row4 geometryUnitBasisMass=geometrySign036Mass4 := by decide +kernel
theorem geometrySign036Source_checked : densePolynomial geometrySign036Row0 geometryUnitBasis=geometrySign036Source := by decide +kernel
theorem geometrySign036Derivative0_checked : derivative geometrySign036Source 0=densePolynomial geometrySign036Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign036Derivative1_checked : derivative geometrySign036Source 1=densePolynomial geometrySign036Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign036Derivative2_checked : derivative geometrySign036Source 2=densePolynomial geometrySign036Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign036Derivative3_checked : derivative geometrySign036Source 3=densePolynomial geometrySign036Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign036Sign_checked : geometrySign036SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
