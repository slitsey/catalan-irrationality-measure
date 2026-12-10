module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign043Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign043Row0_checked : geometrySign043Row0.length=126 ∧
    denseBounds geometrySign043Row0 geometryUnitLower=geometrySign043Bound0 ∧
    denseMass geometrySign043Row0 geometryUnitBasisMass=geometrySign043Mass0 := by decide +kernel
theorem geometrySign043Row1_checked : geometrySign043Row1.length=126 ∧
    denseBounds geometrySign043Row1 geometryUnitLower=geometrySign043Bound1 ∧
    denseMass geometrySign043Row1 geometryUnitBasisMass=geometrySign043Mass1 := by decide +kernel
theorem geometrySign043Row2_checked : geometrySign043Row2.length=126 ∧
    denseBounds geometrySign043Row2 geometryUnitLower=geometrySign043Bound2 ∧
    denseMass geometrySign043Row2 geometryUnitBasisMass=geometrySign043Mass2 := by decide +kernel
theorem geometrySign043Row3_checked : geometrySign043Row3.length=126 ∧
    denseBounds geometrySign043Row3 geometryUnitLower=geometrySign043Bound3 ∧
    denseMass geometrySign043Row3 geometryUnitBasisMass=geometrySign043Mass3 := by decide +kernel
theorem geometrySign043Row4_checked : geometrySign043Row4.length=126 ∧
    denseBounds geometrySign043Row4 geometryUnitLower=geometrySign043Bound4 ∧
    denseMass geometrySign043Row4 geometryUnitBasisMass=geometrySign043Mass4 := by decide +kernel
theorem geometrySign043Source_checked : densePolynomial geometrySign043Row0 geometryUnitBasis=geometrySign043Source := by decide +kernel
theorem geometrySign043Derivative0_checked : derivative geometrySign043Source 0=densePolynomial geometrySign043Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign043Derivative1_checked : derivative geometrySign043Source 1=densePolynomial geometrySign043Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign043Derivative2_checked : derivative geometrySign043Source 2=densePolynomial geometrySign043Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign043Derivative3_checked : derivative geometrySign043Source 3=densePolynomial geometrySign043Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign043Sign_checked : geometrySign043SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
