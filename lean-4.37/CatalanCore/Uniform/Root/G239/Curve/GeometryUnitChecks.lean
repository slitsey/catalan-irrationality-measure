module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryUnitData
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem geometryUnitShared_checked : geometryUnitSharedCheck=true := by decide +kernel
theorem geometryUnitRow0_checked : geometryUnitRow0.length=126 ∧
    denseBounds geometryUnitRow0 geometryUnitLower=geometryUnitBound0 ∧
    denseMass geometryUnitRow0 geometryUnitBasisMass=geometryUnitMass0 := by decide +kernel
theorem geometryUnitRow1_checked : geometryUnitRow1.length=126 ∧
    denseBounds geometryUnitRow1 geometryUnitLower=geometryUnitBound1 ∧
    denseMass geometryUnitRow1 geometryUnitBasisMass=geometryUnitMass1 := by decide +kernel
theorem geometryUnitRow2_checked : geometryUnitRow2.length=126 ∧
    denseBounds geometryUnitRow2 geometryUnitLower=geometryUnitBound2 ∧
    denseMass geometryUnitRow2 geometryUnitBasisMass=geometryUnitMass2 := by decide +kernel
theorem geometryUnitRow3_checked : geometryUnitRow3.length=126 ∧
    denseBounds geometryUnitRow3 geometryUnitLower=geometryUnitBound3 ∧
    denseMass geometryUnitRow3 geometryUnitBasisMass=geometryUnitMass3 := by decide +kernel
theorem geometryUnitRow4_checked : geometryUnitRow4.length=126 ∧
    denseBounds geometryUnitRow4 geometryUnitLower=geometryUnitBound4 ∧
    denseMass geometryUnitRow4 geometryUnitBasisMass=geometryUnitMass4 := by decide +kernel
theorem geometryUnitSource_checked :
    densePolynomial geometryUnitRow0 geometryUnitBasis=geometryUnitSource := by decide +kernel
theorem geometryUnitDerivative0_checked :
    derivative geometryUnitSource 0=densePolynomial geometryUnitRow1 geometryUnitBasis := by decide +kernel
theorem geometryUnitDerivative1_checked :
    derivative geometryUnitSource 1=densePolynomial geometryUnitRow2 geometryUnitBasis := by decide +kernel
theorem geometryUnitDerivative2_checked :
    derivative geometryUnitSource 2=densePolynomial geometryUnitRow3 geometryUnitBasis := by decide +kernel
theorem geometryUnitDerivative3_checked :
    derivative geometryUnitSource 3=densePolynomial geometryUnitRow4 geometryUnitBasis := by decide +kernel
theorem geometryUnitSign_checked : geometryUnitSignCheck=true := by decide +kernel
#print axioms geometryUnitSign_checked
end CatalanCore.Uniform.Root.G239.Curve
