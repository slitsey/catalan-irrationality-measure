module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign018Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign018Row0_checked : geometrySign018Row0.length=126 ∧
    denseBounds geometrySign018Row0 geometryUnitLower=geometrySign018Bound0 ∧
    denseMass geometrySign018Row0 geometryUnitBasisMass=geometrySign018Mass0 := by decide +kernel
theorem geometrySign018Row1_checked : geometrySign018Row1.length=126 ∧
    denseBounds geometrySign018Row1 geometryUnitLower=geometrySign018Bound1 ∧
    denseMass geometrySign018Row1 geometryUnitBasisMass=geometrySign018Mass1 := by decide +kernel
theorem geometrySign018Row2_checked : geometrySign018Row2.length=126 ∧
    denseBounds geometrySign018Row2 geometryUnitLower=geometrySign018Bound2 ∧
    denseMass geometrySign018Row2 geometryUnitBasisMass=geometrySign018Mass2 := by decide +kernel
theorem geometrySign018Row3_checked : geometrySign018Row3.length=126 ∧
    denseBounds geometrySign018Row3 geometryUnitLower=geometrySign018Bound3 ∧
    denseMass geometrySign018Row3 geometryUnitBasisMass=geometrySign018Mass3 := by decide +kernel
theorem geometrySign018Row4_checked : geometrySign018Row4.length=126 ∧
    denseBounds geometrySign018Row4 geometryUnitLower=geometrySign018Bound4 ∧
    denseMass geometrySign018Row4 geometryUnitBasisMass=geometrySign018Mass4 := by decide +kernel
theorem geometrySign018Source_checked : densePolynomial geometrySign018Row0 geometryUnitBasis=geometrySign018Source := by decide +kernel
theorem geometrySign018Derivative0_checked : derivative geometrySign018Source 0=densePolynomial geometrySign018Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign018Derivative1_checked : derivative geometrySign018Source 1=densePolynomial geometrySign018Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign018Derivative2_checked : derivative geometrySign018Source 2=densePolynomial geometrySign018Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign018Derivative3_checked : derivative geometrySign018Source 3=densePolynomial geometrySign018Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign018Sign_checked : geometrySign018SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
