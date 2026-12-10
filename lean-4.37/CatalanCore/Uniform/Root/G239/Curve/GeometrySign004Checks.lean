module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign004Data
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometrySign004Row0_checked : geometrySign004Row0.length=126 ∧
    denseBounds geometrySign004Row0 geometryUnitLower=geometrySign004Bound0 ∧
    denseMass geometrySign004Row0 geometryUnitBasisMass=geometrySign004Mass0 := by decide +kernel
theorem geometrySign004Row1_checked : geometrySign004Row1.length=126 ∧
    denseBounds geometrySign004Row1 geometryUnitLower=geometrySign004Bound1 ∧
    denseMass geometrySign004Row1 geometryUnitBasisMass=geometrySign004Mass1 := by decide +kernel
theorem geometrySign004Row2_checked : geometrySign004Row2.length=126 ∧
    denseBounds geometrySign004Row2 geometryUnitLower=geometrySign004Bound2 ∧
    denseMass geometrySign004Row2 geometryUnitBasisMass=geometrySign004Mass2 := by decide +kernel
theorem geometrySign004Row3_checked : geometrySign004Row3.length=126 ∧
    denseBounds geometrySign004Row3 geometryUnitLower=geometrySign004Bound3 ∧
    denseMass geometrySign004Row3 geometryUnitBasisMass=geometrySign004Mass3 := by decide +kernel
theorem geometrySign004Row4_checked : geometrySign004Row4.length=126 ∧
    denseBounds geometrySign004Row4 geometryUnitLower=geometrySign004Bound4 ∧
    denseMass geometrySign004Row4 geometryUnitBasisMass=geometrySign004Mass4 := by decide +kernel
theorem geometrySign004Source_checked : densePolynomial geometrySign004Row0 geometryUnitBasis=geometrySign004Source := by decide +kernel
theorem geometrySign004Derivative0_checked : derivative geometrySign004Source 0=densePolynomial geometrySign004Row1 geometryUnitBasis := by decide +kernel
theorem geometrySign004Derivative1_checked : derivative geometrySign004Source 1=densePolynomial geometrySign004Row2 geometryUnitBasis := by decide +kernel
theorem geometrySign004Derivative2_checked : derivative geometrySign004Source 2=densePolynomial geometrySign004Row3 geometryUnitBasis := by decide +kernel
theorem geometrySign004Derivative3_checked : derivative geometrySign004Source 3=densePolynomial geometrySign004Row4 geometryUnitBasis := by decide +kernel
theorem geometrySign004Sign_checked : geometrySign004SignCheck=true := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve
