module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign024Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign024Row0_checked : geometrySign024Row0.length=126 ∧
    denseBounds geometrySign024Row0 geometryUnitLower=geometrySign024Bound0 ∧
    denseMass geometrySign024Row0 geometryUnitBasisMass=geometrySign024Mass0 := by decide +kernel
theorem geometrySign024Row1_checked : geometrySign024Row1.length=126 ∧
    denseBounds geometrySign024Row1 geometryUnitLower=geometrySign024Bound1 ∧
    denseMass geometrySign024Row1 geometryUnitBasisMass=geometrySign024Mass1 := by decide +kernel
theorem geometrySign024Row2_checked : geometrySign024Row2.length=126 ∧
    denseBounds geometrySign024Row2 geometryUnitLower=geometrySign024Bound2 ∧
    denseMass geometrySign024Row2 geometryUnitBasisMass=geometrySign024Mass2 := by decide +kernel
theorem geometrySign024Row3_checked : geometrySign024Row3.length=126 ∧
    denseBounds geometrySign024Row3 geometryUnitLower=geometrySign024Bound3 ∧
    denseMass geometrySign024Row3 geometryUnitBasisMass=geometrySign024Mass3 := by decide +kernel
theorem geometrySign024Row4_checked : geometrySign024Row4.length=126 ∧
    denseBounds geometrySign024Row4 geometryUnitLower=geometrySign024Bound4 ∧
    denseMass geometrySign024Row4 geometryUnitBasisMass=geometrySign024Mass4 := by decide +kernel
theorem geometrySign024Source_checked : densePolynomial geometrySign024Row0 geometryUnitBasis=geometrySign024Source := by decide +kernel
theorem geometrySign024Derivative0_checked : derivative geometrySign024Source 0=densePolynomial geometrySign024Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign024Derivative1_checked : derivative geometrySign024Source 1=densePolynomial geometrySign024Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign024Derivative2_checked : derivative geometrySign024Source 2=densePolynomial geometrySign024Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign024Derivative3_checked : derivative geometrySign024Source 3=densePolynomial geometrySign024Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign024Sign_checked : geometrySign024SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
