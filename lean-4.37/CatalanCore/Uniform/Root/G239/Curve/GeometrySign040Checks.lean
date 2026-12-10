module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign040Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign040Row0_checked : geometrySign040Row0.length=126 ∧
    denseBounds geometrySign040Row0 geometryUnitLower=geometrySign040Bound0 ∧
    denseMass geometrySign040Row0 geometryUnitBasisMass=geometrySign040Mass0 := by decide +kernel
theorem geometrySign040Row1_checked : geometrySign040Row1.length=126 ∧
    denseBounds geometrySign040Row1 geometryUnitLower=geometrySign040Bound1 ∧
    denseMass geometrySign040Row1 geometryUnitBasisMass=geometrySign040Mass1 := by decide +kernel
theorem geometrySign040Row2_checked : geometrySign040Row2.length=126 ∧
    denseBounds geometrySign040Row2 geometryUnitLower=geometrySign040Bound2 ∧
    denseMass geometrySign040Row2 geometryUnitBasisMass=geometrySign040Mass2 := by decide +kernel
theorem geometrySign040Row3_checked : geometrySign040Row3.length=126 ∧
    denseBounds geometrySign040Row3 geometryUnitLower=geometrySign040Bound3 ∧
    denseMass geometrySign040Row3 geometryUnitBasisMass=geometrySign040Mass3 := by decide +kernel
theorem geometrySign040Row4_checked : geometrySign040Row4.length=126 ∧
    denseBounds geometrySign040Row4 geometryUnitLower=geometrySign040Bound4 ∧
    denseMass geometrySign040Row4 geometryUnitBasisMass=geometrySign040Mass4 := by decide +kernel
theorem geometrySign040Source_checked : densePolynomial geometrySign040Row0 geometryUnitBasis=geometrySign040Source := by decide +kernel
theorem geometrySign040Derivative0_checked : derivative geometrySign040Source 0=densePolynomial geometrySign040Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign040Derivative1_checked : derivative geometrySign040Source 1=densePolynomial geometrySign040Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign040Derivative2_checked : derivative geometrySign040Source 2=densePolynomial geometrySign040Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign040Derivative3_checked : derivative geometrySign040Source 3=densePolynomial geometrySign040Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign040Sign_checked : geometrySign040SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
