module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign002Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign002Row0_checked : geometrySign002Row0.length=126 ∧
    denseBounds geometrySign002Row0 geometryUnitLower=geometrySign002Bound0 ∧
    denseMass geometrySign002Row0 geometryUnitBasisMass=geometrySign002Mass0 := by decide +kernel
theorem geometrySign002Row1_checked : geometrySign002Row1.length=126 ∧
    denseBounds geometrySign002Row1 geometryUnitLower=geometrySign002Bound1 ∧
    denseMass geometrySign002Row1 geometryUnitBasisMass=geometrySign002Mass1 := by decide +kernel
theorem geometrySign002Row2_checked : geometrySign002Row2.length=126 ∧
    denseBounds geometrySign002Row2 geometryUnitLower=geometrySign002Bound2 ∧
    denseMass geometrySign002Row2 geometryUnitBasisMass=geometrySign002Mass2 := by decide +kernel
theorem geometrySign002Row3_checked : geometrySign002Row3.length=126 ∧
    denseBounds geometrySign002Row3 geometryUnitLower=geometrySign002Bound3 ∧
    denseMass geometrySign002Row3 geometryUnitBasisMass=geometrySign002Mass3 := by decide +kernel
theorem geometrySign002Row4_checked : geometrySign002Row4.length=126 ∧
    denseBounds geometrySign002Row4 geometryUnitLower=geometrySign002Bound4 ∧
    denseMass geometrySign002Row4 geometryUnitBasisMass=geometrySign002Mass4 := by decide +kernel
theorem geometrySign002Source_checked : densePolynomial geometrySign002Row0 geometryUnitBasis=geometrySign002Source := by decide +kernel
theorem geometrySign002Derivative0_checked : derivative geometrySign002Source 0=densePolynomial geometrySign002Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign002Derivative1_checked : derivative geometrySign002Source 1=densePolynomial geometrySign002Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign002Derivative2_checked : derivative geometrySign002Source 2=densePolynomial geometrySign002Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign002Derivative3_checked : derivative geometrySign002Source 3=densePolynomial geometrySign002Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign002Sign_checked : geometrySign002SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
