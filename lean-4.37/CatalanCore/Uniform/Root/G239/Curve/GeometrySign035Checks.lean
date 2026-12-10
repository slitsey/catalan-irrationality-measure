module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign035Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign035Row0_checked : geometrySign035Row0.length=126 ∧
    denseBounds geometrySign035Row0 geometryUnitLower=geometrySign035Bound0 ∧
    denseMass geometrySign035Row0 geometryUnitBasisMass=geometrySign035Mass0 := by decide +kernel
theorem geometrySign035Row1_checked : geometrySign035Row1.length=126 ∧
    denseBounds geometrySign035Row1 geometryUnitLower=geometrySign035Bound1 ∧
    denseMass geometrySign035Row1 geometryUnitBasisMass=geometrySign035Mass1 := by decide +kernel
theorem geometrySign035Row2_checked : geometrySign035Row2.length=126 ∧
    denseBounds geometrySign035Row2 geometryUnitLower=geometrySign035Bound2 ∧
    denseMass geometrySign035Row2 geometryUnitBasisMass=geometrySign035Mass2 := by decide +kernel
theorem geometrySign035Row3_checked : geometrySign035Row3.length=126 ∧
    denseBounds geometrySign035Row3 geometryUnitLower=geometrySign035Bound3 ∧
    denseMass geometrySign035Row3 geometryUnitBasisMass=geometrySign035Mass3 := by decide +kernel
theorem geometrySign035Row4_checked : geometrySign035Row4.length=126 ∧
    denseBounds geometrySign035Row4 geometryUnitLower=geometrySign035Bound4 ∧
    denseMass geometrySign035Row4 geometryUnitBasisMass=geometrySign035Mass4 := by decide +kernel
theorem geometrySign035Source_checked : densePolynomial geometrySign035Row0 geometryUnitBasis=geometrySign035Source := by decide +kernel
theorem geometrySign035Derivative0_checked : derivative geometrySign035Source 0=densePolynomial geometrySign035Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign035Derivative1_checked : derivative geometrySign035Source 1=densePolynomial geometrySign035Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign035Derivative2_checked : derivative geometrySign035Source 2=densePolynomial geometrySign035Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign035Derivative3_checked : derivative geometrySign035Source 3=densePolynomial geometrySign035Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign035Sign_checked : geometrySign035SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
