module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign049Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign049Row0_checked : geometrySign049Row0.length=126 ∧
    denseBounds geometrySign049Row0 geometryUnitLower=geometrySign049Bound0 ∧
    denseMass geometrySign049Row0 geometryUnitBasisMass=geometrySign049Mass0 := by decide +kernel
theorem geometrySign049Row1_checked : geometrySign049Row1.length=126 ∧
    denseBounds geometrySign049Row1 geometryUnitLower=geometrySign049Bound1 ∧
    denseMass geometrySign049Row1 geometryUnitBasisMass=geometrySign049Mass1 := by decide +kernel
theorem geometrySign049Row2_checked : geometrySign049Row2.length=126 ∧
    denseBounds geometrySign049Row2 geometryUnitLower=geometrySign049Bound2 ∧
    denseMass geometrySign049Row2 geometryUnitBasisMass=geometrySign049Mass2 := by decide +kernel
theorem geometrySign049Row3_checked : geometrySign049Row3.length=126 ∧
    denseBounds geometrySign049Row3 geometryUnitLower=geometrySign049Bound3 ∧
    denseMass geometrySign049Row3 geometryUnitBasisMass=geometrySign049Mass3 := by decide +kernel
theorem geometrySign049Row4_checked : geometrySign049Row4.length=126 ∧
    denseBounds geometrySign049Row4 geometryUnitLower=geometrySign049Bound4 ∧
    denseMass geometrySign049Row4 geometryUnitBasisMass=geometrySign049Mass4 := by decide +kernel
theorem geometrySign049Source_checked : densePolynomial geometrySign049Row0 geometryUnitBasis=geometrySign049Source := by decide +kernel
theorem geometrySign049Derivative0_checked : derivative geometrySign049Source 0=densePolynomial geometrySign049Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign049Derivative1_checked : derivative geometrySign049Source 1=densePolynomial geometrySign049Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign049Derivative2_checked : derivative geometrySign049Source 2=densePolynomial geometrySign049Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign049Derivative3_checked : derivative geometrySign049Source 3=densePolynomial geometrySign049Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign049Sign_checked : geometrySign049SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
