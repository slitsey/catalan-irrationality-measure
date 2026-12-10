module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign044Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign044Row0_checked : geometrySign044Row0.length=126 ∧
    denseBounds geometrySign044Row0 geometryUnitLower=geometrySign044Bound0 ∧
    denseMass geometrySign044Row0 geometryUnitBasisMass=geometrySign044Mass0 := by decide +kernel
theorem geometrySign044Row1_checked : geometrySign044Row1.length=126 ∧
    denseBounds geometrySign044Row1 geometryUnitLower=geometrySign044Bound1 ∧
    denseMass geometrySign044Row1 geometryUnitBasisMass=geometrySign044Mass1 := by decide +kernel
theorem geometrySign044Row2_checked : geometrySign044Row2.length=126 ∧
    denseBounds geometrySign044Row2 geometryUnitLower=geometrySign044Bound2 ∧
    denseMass geometrySign044Row2 geometryUnitBasisMass=geometrySign044Mass2 := by decide +kernel
theorem geometrySign044Row3_checked : geometrySign044Row3.length=126 ∧
    denseBounds geometrySign044Row3 geometryUnitLower=geometrySign044Bound3 ∧
    denseMass geometrySign044Row3 geometryUnitBasisMass=geometrySign044Mass3 := by decide +kernel
theorem geometrySign044Row4_checked : geometrySign044Row4.length=126 ∧
    denseBounds geometrySign044Row4 geometryUnitLower=geometrySign044Bound4 ∧
    denseMass geometrySign044Row4 geometryUnitBasisMass=geometrySign044Mass4 := by decide +kernel
theorem geometrySign044Source_checked : densePolynomial geometrySign044Row0 geometryUnitBasis=geometrySign044Source := by decide +kernel
theorem geometrySign044Derivative0_checked : derivative geometrySign044Source 0=densePolynomial geometrySign044Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign044Derivative1_checked : derivative geometrySign044Source 1=densePolynomial geometrySign044Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign044Derivative2_checked : derivative geometrySign044Source 2=densePolynomial geometrySign044Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign044Derivative3_checked : derivative geometrySign044Source 3=densePolynomial geometrySign044Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign044Sign_checked : geometrySign044SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
