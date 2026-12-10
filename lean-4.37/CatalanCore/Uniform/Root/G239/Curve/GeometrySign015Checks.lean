module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign015Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign015Row0_checked : geometrySign015Row0.length=126 ∧
    denseBounds geometrySign015Row0 geometryUnitLower=geometrySign015Bound0 ∧
    denseMass geometrySign015Row0 geometryUnitBasisMass=geometrySign015Mass0 := by decide +kernel
theorem geometrySign015Row1_checked : geometrySign015Row1.length=126 ∧
    denseBounds geometrySign015Row1 geometryUnitLower=geometrySign015Bound1 ∧
    denseMass geometrySign015Row1 geometryUnitBasisMass=geometrySign015Mass1 := by decide +kernel
theorem geometrySign015Row2_checked : geometrySign015Row2.length=126 ∧
    denseBounds geometrySign015Row2 geometryUnitLower=geometrySign015Bound2 ∧
    denseMass geometrySign015Row2 geometryUnitBasisMass=geometrySign015Mass2 := by decide +kernel
theorem geometrySign015Row3_checked : geometrySign015Row3.length=126 ∧
    denseBounds geometrySign015Row3 geometryUnitLower=geometrySign015Bound3 ∧
    denseMass geometrySign015Row3 geometryUnitBasisMass=geometrySign015Mass3 := by decide +kernel
theorem geometrySign015Row4_checked : geometrySign015Row4.length=126 ∧
    denseBounds geometrySign015Row4 geometryUnitLower=geometrySign015Bound4 ∧
    denseMass geometrySign015Row4 geometryUnitBasisMass=geometrySign015Mass4 := by decide +kernel
theorem geometrySign015Source_checked : densePolynomial geometrySign015Row0 geometryUnitBasis=geometrySign015Source := by decide +kernel
theorem geometrySign015Derivative0_checked : derivative geometrySign015Source 0=densePolynomial geometrySign015Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign015Derivative1_checked : derivative geometrySign015Source 1=densePolynomial geometrySign015Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign015Derivative2_checked : derivative geometrySign015Source 2=densePolynomial geometrySign015Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign015Derivative3_checked : derivative geometrySign015Source 3=densePolynomial geometrySign015Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign015Sign_checked : geometrySign015SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
