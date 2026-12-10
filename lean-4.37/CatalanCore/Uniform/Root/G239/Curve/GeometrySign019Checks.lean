module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign019Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign019Row0_checked : geometrySign019Row0.length=126 ∧
    denseBounds geometrySign019Row0 geometryUnitLower=geometrySign019Bound0 ∧
    denseMass geometrySign019Row0 geometryUnitBasisMass=geometrySign019Mass0 := by decide +kernel
theorem geometrySign019Row1_checked : geometrySign019Row1.length=126 ∧
    denseBounds geometrySign019Row1 geometryUnitLower=geometrySign019Bound1 ∧
    denseMass geometrySign019Row1 geometryUnitBasisMass=geometrySign019Mass1 := by decide +kernel
theorem geometrySign019Row2_checked : geometrySign019Row2.length=126 ∧
    denseBounds geometrySign019Row2 geometryUnitLower=geometrySign019Bound2 ∧
    denseMass geometrySign019Row2 geometryUnitBasisMass=geometrySign019Mass2 := by decide +kernel
theorem geometrySign019Row3_checked : geometrySign019Row3.length=126 ∧
    denseBounds geometrySign019Row3 geometryUnitLower=geometrySign019Bound3 ∧
    denseMass geometrySign019Row3 geometryUnitBasisMass=geometrySign019Mass3 := by decide +kernel
theorem geometrySign019Row4_checked : geometrySign019Row4.length=126 ∧
    denseBounds geometrySign019Row4 geometryUnitLower=geometrySign019Bound4 ∧
    denseMass geometrySign019Row4 geometryUnitBasisMass=geometrySign019Mass4 := by decide +kernel
theorem geometrySign019Source_checked : densePolynomial geometrySign019Row0 geometryUnitBasis=geometrySign019Source := by decide +kernel
theorem geometrySign019Derivative0_checked : derivative geometrySign019Source 0=densePolynomial geometrySign019Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign019Derivative1_checked : derivative geometrySign019Source 1=densePolynomial geometrySign019Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign019Derivative2_checked : derivative geometrySign019Source 2=densePolynomial geometrySign019Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign019Derivative3_checked : derivative geometrySign019Source 3=densePolynomial geometrySign019Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign019Sign_checked : geometrySign019SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
