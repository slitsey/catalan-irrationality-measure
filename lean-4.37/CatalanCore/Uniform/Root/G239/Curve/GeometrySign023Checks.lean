module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign023Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign023Row0_checked : geometrySign023Row0.length=126 ∧
    denseBounds geometrySign023Row0 geometryUnitLower=geometrySign023Bound0 ∧
    denseMass geometrySign023Row0 geometryUnitBasisMass=geometrySign023Mass0 := by decide +kernel
theorem geometrySign023Row1_checked : geometrySign023Row1.length=126 ∧
    denseBounds geometrySign023Row1 geometryUnitLower=geometrySign023Bound1 ∧
    denseMass geometrySign023Row1 geometryUnitBasisMass=geometrySign023Mass1 := by decide +kernel
theorem geometrySign023Row2_checked : geometrySign023Row2.length=126 ∧
    denseBounds geometrySign023Row2 geometryUnitLower=geometrySign023Bound2 ∧
    denseMass geometrySign023Row2 geometryUnitBasisMass=geometrySign023Mass2 := by decide +kernel
theorem geometrySign023Row3_checked : geometrySign023Row3.length=126 ∧
    denseBounds geometrySign023Row3 geometryUnitLower=geometrySign023Bound3 ∧
    denseMass geometrySign023Row3 geometryUnitBasisMass=geometrySign023Mass3 := by decide +kernel
theorem geometrySign023Row4_checked : geometrySign023Row4.length=126 ∧
    denseBounds geometrySign023Row4 geometryUnitLower=geometrySign023Bound4 ∧
    denseMass geometrySign023Row4 geometryUnitBasisMass=geometrySign023Mass4 := by decide +kernel
theorem geometrySign023Source_checked : densePolynomial geometrySign023Row0 geometryUnitBasis=geometrySign023Source := by decide +kernel
theorem geometrySign023Derivative0_checked : derivative geometrySign023Source 0=densePolynomial geometrySign023Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign023Derivative1_checked : derivative geometrySign023Source 1=densePolynomial geometrySign023Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign023Derivative2_checked : derivative geometrySign023Source 2=densePolynomial geometrySign023Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign023Derivative3_checked : derivative geometrySign023Source 3=densePolynomial geometrySign023Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign023Sign_checked : geometrySign023SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
