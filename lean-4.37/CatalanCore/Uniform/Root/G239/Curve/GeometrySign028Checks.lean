module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign028Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign028Row0_checked : geometrySign028Row0.length=126 ∧
    denseBounds geometrySign028Row0 geometryUnitLower=geometrySign028Bound0 ∧
    denseMass geometrySign028Row0 geometryUnitBasisMass=geometrySign028Mass0 := by decide +kernel
theorem geometrySign028Row1_checked : geometrySign028Row1.length=126 ∧
    denseBounds geometrySign028Row1 geometryUnitLower=geometrySign028Bound1 ∧
    denseMass geometrySign028Row1 geometryUnitBasisMass=geometrySign028Mass1 := by decide +kernel
theorem geometrySign028Row2_checked : geometrySign028Row2.length=126 ∧
    denseBounds geometrySign028Row2 geometryUnitLower=geometrySign028Bound2 ∧
    denseMass geometrySign028Row2 geometryUnitBasisMass=geometrySign028Mass2 := by decide +kernel
theorem geometrySign028Row3_checked : geometrySign028Row3.length=126 ∧
    denseBounds geometrySign028Row3 geometryUnitLower=geometrySign028Bound3 ∧
    denseMass geometrySign028Row3 geometryUnitBasisMass=geometrySign028Mass3 := by decide +kernel
theorem geometrySign028Row4_checked : geometrySign028Row4.length=126 ∧
    denseBounds geometrySign028Row4 geometryUnitLower=geometrySign028Bound4 ∧
    denseMass geometrySign028Row4 geometryUnitBasisMass=geometrySign028Mass4 := by decide +kernel
theorem geometrySign028Source_checked : densePolynomial geometrySign028Row0 geometryUnitBasis=geometrySign028Source := by decide +kernel
theorem geometrySign028Derivative0_checked : derivative geometrySign028Source 0=densePolynomial geometrySign028Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign028Derivative1_checked : derivative geometrySign028Source 1=densePolynomial geometrySign028Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign028Derivative2_checked : derivative geometrySign028Source 2=densePolynomial geometrySign028Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign028Derivative3_checked : derivative geometrySign028Source 3=densePolynomial geometrySign028Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign028Sign_checked : geometrySign028SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
