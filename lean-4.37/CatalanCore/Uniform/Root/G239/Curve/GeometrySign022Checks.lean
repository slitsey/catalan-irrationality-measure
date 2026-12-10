module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign022Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign022Row0_checked : geometrySign022Row0.length=126 ∧
    denseBounds geometrySign022Row0 geometryUnitLower=geometrySign022Bound0 ∧
    denseMass geometrySign022Row0 geometryUnitBasisMass=geometrySign022Mass0 := by decide +kernel
theorem geometrySign022Row1_checked : geometrySign022Row1.length=126 ∧
    denseBounds geometrySign022Row1 geometryUnitLower=geometrySign022Bound1 ∧
    denseMass geometrySign022Row1 geometryUnitBasisMass=geometrySign022Mass1 := by decide +kernel
theorem geometrySign022Row2_checked : geometrySign022Row2.length=126 ∧
    denseBounds geometrySign022Row2 geometryUnitLower=geometrySign022Bound2 ∧
    denseMass geometrySign022Row2 geometryUnitBasisMass=geometrySign022Mass2 := by decide +kernel
theorem geometrySign022Row3_checked : geometrySign022Row3.length=126 ∧
    denseBounds geometrySign022Row3 geometryUnitLower=geometrySign022Bound3 ∧
    denseMass geometrySign022Row3 geometryUnitBasisMass=geometrySign022Mass3 := by decide +kernel
theorem geometrySign022Row4_checked : geometrySign022Row4.length=126 ∧
    denseBounds geometrySign022Row4 geometryUnitLower=geometrySign022Bound4 ∧
    denseMass geometrySign022Row4 geometryUnitBasisMass=geometrySign022Mass4 := by decide +kernel
theorem geometrySign022Source_checked : densePolynomial geometrySign022Row0 geometryUnitBasis=geometrySign022Source := by decide +kernel
theorem geometrySign022Derivative0_checked : derivative geometrySign022Source 0=densePolynomial geometrySign022Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign022Derivative1_checked : derivative geometrySign022Source 1=densePolynomial geometrySign022Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign022Derivative2_checked : derivative geometrySign022Source 2=densePolynomial geometrySign022Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign022Derivative3_checked : derivative geometrySign022Source 3=densePolynomial geometrySign022Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign022Sign_checked : geometrySign022SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
