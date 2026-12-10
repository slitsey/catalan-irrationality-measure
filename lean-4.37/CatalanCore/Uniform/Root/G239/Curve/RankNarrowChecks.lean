module
public import CatalanCore.Uniform.Root.G239.Curve.RankNarrowData
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
theorem rankNarrow000Row0_checked : rankNarrow000Row0.length=126 ∧
    denseBounds rankNarrow000Row0 geometryUnitLower=rankNarrow000Bound0 ∧
    denseMass rankNarrow000Row0 geometryUnitBasisMass=rankNarrow000Mass0 := by decide +kernel
theorem rankNarrow000Row1_checked : rankNarrow000Row1.length=126 ∧
    denseBounds rankNarrow000Row1 geometryUnitLower=rankNarrow000Bound1 ∧
    denseMass rankNarrow000Row1 geometryUnitBasisMass=rankNarrow000Mass1 := by decide +kernel
theorem rankNarrow000Row2_checked : rankNarrow000Row2.length=126 ∧
    denseBounds rankNarrow000Row2 geometryUnitLower=rankNarrow000Bound2 ∧
    denseMass rankNarrow000Row2 geometryUnitBasisMass=rankNarrow000Mass2 := by decide +kernel
theorem rankNarrow000Row3_checked : rankNarrow000Row3.length=126 ∧
    denseBounds rankNarrow000Row3 geometryUnitLower=rankNarrow000Bound3 ∧
    denseMass rankNarrow000Row3 geometryUnitBasisMass=rankNarrow000Mass3 := by decide +kernel
theorem rankNarrow000Row4_checked : rankNarrow000Row4.length=126 ∧
    denseBounds rankNarrow000Row4 geometryUnitLower=rankNarrow000Bound4 ∧
    denseMass rankNarrow000Row4 geometryUnitBasisMass=rankNarrow000Mass4 := by decide +kernel
theorem rankNarrow000Source_checked : densePolynomial rankNarrow000Row0 geometryUnitBasis=rankNarrow000Source := by decide +kernel
theorem rankNarrow000Derivative0_checked : derivative rankNarrow000Source 0=densePolynomial rankNarrow000Row1 geometryUnitBasis := by decide +kernel
theorem rankNarrow000Derivative1_checked : derivative rankNarrow000Source 1=densePolynomial rankNarrow000Row2 geometryUnitBasis := by decide +kernel
theorem rankNarrow000Derivative2_checked : derivative rankNarrow000Source 2=densePolynomial rankNarrow000Row3 geometryUnitBasis := by decide +kernel
theorem rankNarrow000Derivative3_checked : derivative rankNarrow000Source 3=densePolynomial rankNarrow000Row4 geometryUnitBasis := by decide +kernel
theorem rankNarrow000Sign_checked : rankNarrow000SignCheck=true := by decide +kernel

theorem rankNarrow001Row0_checked : rankNarrow001Row0.length=126 ∧
    denseBounds rankNarrow001Row0 geometryUnitLower=rankNarrow001Bound0 ∧
    denseMass rankNarrow001Row0 geometryUnitBasisMass=rankNarrow001Mass0 := by decide +kernel
theorem rankNarrow001Row1_checked : rankNarrow001Row1.length=126 ∧
    denseBounds rankNarrow001Row1 geometryUnitLower=rankNarrow001Bound1 ∧
    denseMass rankNarrow001Row1 geometryUnitBasisMass=rankNarrow001Mass1 := by decide +kernel
theorem rankNarrow001Row2_checked : rankNarrow001Row2.length=126 ∧
    denseBounds rankNarrow001Row2 geometryUnitLower=rankNarrow001Bound2 ∧
    denseMass rankNarrow001Row2 geometryUnitBasisMass=rankNarrow001Mass2 := by decide +kernel
theorem rankNarrow001Row3_checked : rankNarrow001Row3.length=126 ∧
    denseBounds rankNarrow001Row3 geometryUnitLower=rankNarrow001Bound3 ∧
    denseMass rankNarrow001Row3 geometryUnitBasisMass=rankNarrow001Mass3 := by decide +kernel
theorem rankNarrow001Row4_checked : rankNarrow001Row4.length=126 ∧
    denseBounds rankNarrow001Row4 geometryUnitLower=rankNarrow001Bound4 ∧
    denseMass rankNarrow001Row4 geometryUnitBasisMass=rankNarrow001Mass4 := by decide +kernel
theorem rankNarrow001Source_checked : densePolynomial rankNarrow001Row0 geometryUnitBasis=rankNarrow001Source := by decide +kernel
theorem rankNarrow001Derivative0_checked : derivative rankNarrow001Source 0=densePolynomial rankNarrow001Row1 geometryUnitBasis := by decide +kernel
theorem rankNarrow001Derivative1_checked : derivative rankNarrow001Source 1=densePolynomial rankNarrow001Row2 geometryUnitBasis := by decide +kernel
theorem rankNarrow001Derivative2_checked : derivative rankNarrow001Source 2=densePolynomial rankNarrow001Row3 geometryUnitBasis := by decide +kernel
theorem rankNarrow001Derivative3_checked : derivative rankNarrow001Source 3=densePolynomial rankNarrow001Row4 geometryUnitBasis := by decide +kernel
theorem rankNarrow001Sign_checked : rankNarrow001SignCheck=true := by decide +kernel

theorem rankNarrow002Row0_checked : rankNarrow002Row0.length=126 ∧
    denseBounds rankNarrow002Row0 geometryUnitLower=rankNarrow002Bound0 ∧
    denseMass rankNarrow002Row0 geometryUnitBasisMass=rankNarrow002Mass0 := by decide +kernel
theorem rankNarrow002Row1_checked : rankNarrow002Row1.length=126 ∧
    denseBounds rankNarrow002Row1 geometryUnitLower=rankNarrow002Bound1 ∧
    denseMass rankNarrow002Row1 geometryUnitBasisMass=rankNarrow002Mass1 := by decide +kernel
theorem rankNarrow002Row2_checked : rankNarrow002Row2.length=126 ∧
    denseBounds rankNarrow002Row2 geometryUnitLower=rankNarrow002Bound2 ∧
    denseMass rankNarrow002Row2 geometryUnitBasisMass=rankNarrow002Mass2 := by decide +kernel
theorem rankNarrow002Row3_checked : rankNarrow002Row3.length=126 ∧
    denseBounds rankNarrow002Row3 geometryUnitLower=rankNarrow002Bound3 ∧
    denseMass rankNarrow002Row3 geometryUnitBasisMass=rankNarrow002Mass3 := by decide +kernel
theorem rankNarrow002Row4_checked : rankNarrow002Row4.length=126 ∧
    denseBounds rankNarrow002Row4 geometryUnitLower=rankNarrow002Bound4 ∧
    denseMass rankNarrow002Row4 geometryUnitBasisMass=rankNarrow002Mass4 := by decide +kernel
theorem rankNarrow002Source_checked : densePolynomial rankNarrow002Row0 geometryUnitBasis=rankNarrow002Source := by decide +kernel
theorem rankNarrow002Derivative0_checked : derivative rankNarrow002Source 0=densePolynomial rankNarrow002Row1 geometryUnitBasis := by decide +kernel
theorem rankNarrow002Derivative1_checked : derivative rankNarrow002Source 1=densePolynomial rankNarrow002Row2 geometryUnitBasis := by decide +kernel
theorem rankNarrow002Derivative2_checked : derivative rankNarrow002Source 2=densePolynomial rankNarrow002Row3 geometryUnitBasis := by decide +kernel
theorem rankNarrow002Derivative3_checked : derivative rankNarrow002Source 3=densePolynomial rankNarrow002Row4 geometryUnitBasis := by decide +kernel
theorem rankNarrow002Sign_checked : rankNarrow002SignCheck=true := by decide +kernel

theorem rankNarrow003Row0_checked : rankNarrow003Row0.length=126 ∧
    denseBounds rankNarrow003Row0 geometryUnitLower=rankNarrow003Bound0 ∧
    denseMass rankNarrow003Row0 geometryUnitBasisMass=rankNarrow003Mass0 := by decide +kernel
theorem rankNarrow003Row1_checked : rankNarrow003Row1.length=126 ∧
    denseBounds rankNarrow003Row1 geometryUnitLower=rankNarrow003Bound1 ∧
    denseMass rankNarrow003Row1 geometryUnitBasisMass=rankNarrow003Mass1 := by decide +kernel
theorem rankNarrow003Row2_checked : rankNarrow003Row2.length=126 ∧
    denseBounds rankNarrow003Row2 geometryUnitLower=rankNarrow003Bound2 ∧
    denseMass rankNarrow003Row2 geometryUnitBasisMass=rankNarrow003Mass2 := by decide +kernel
theorem rankNarrow003Row3_checked : rankNarrow003Row3.length=126 ∧
    denseBounds rankNarrow003Row3 geometryUnitLower=rankNarrow003Bound3 ∧
    denseMass rankNarrow003Row3 geometryUnitBasisMass=rankNarrow003Mass3 := by decide +kernel
theorem rankNarrow003Row4_checked : rankNarrow003Row4.length=126 ∧
    denseBounds rankNarrow003Row4 geometryUnitLower=rankNarrow003Bound4 ∧
    denseMass rankNarrow003Row4 geometryUnitBasisMass=rankNarrow003Mass4 := by decide +kernel
theorem rankNarrow003Source_checked : densePolynomial rankNarrow003Row0 geometryUnitBasis=rankNarrow003Source := by decide +kernel
theorem rankNarrow003Derivative0_checked : derivative rankNarrow003Source 0=densePolynomial rankNarrow003Row1 geometryUnitBasis := by decide +kernel
theorem rankNarrow003Derivative1_checked : derivative rankNarrow003Source 1=densePolynomial rankNarrow003Row2 geometryUnitBasis := by decide +kernel
theorem rankNarrow003Derivative2_checked : derivative rankNarrow003Source 2=densePolynomial rankNarrow003Row3 geometryUnitBasis := by decide +kernel
theorem rankNarrow003Derivative3_checked : derivative rankNarrow003Source 3=densePolynomial rankNarrow003Row4 geometryUnitBasis := by decide +kernel
theorem rankNarrow003Sign_checked : rankNarrow003SignCheck=true := by decide +kernel

theorem rankNarrow004Row0_checked : rankNarrow004Row0.length=126 ∧
    denseBounds rankNarrow004Row0 geometryUnitLower=rankNarrow004Bound0 ∧
    denseMass rankNarrow004Row0 geometryUnitBasisMass=rankNarrow004Mass0 := by decide +kernel
theorem rankNarrow004Row1_checked : rankNarrow004Row1.length=126 ∧
    denseBounds rankNarrow004Row1 geometryUnitLower=rankNarrow004Bound1 ∧
    denseMass rankNarrow004Row1 geometryUnitBasisMass=rankNarrow004Mass1 := by decide +kernel
theorem rankNarrow004Row2_checked : rankNarrow004Row2.length=126 ∧
    denseBounds rankNarrow004Row2 geometryUnitLower=rankNarrow004Bound2 ∧
    denseMass rankNarrow004Row2 geometryUnitBasisMass=rankNarrow004Mass2 := by decide +kernel
theorem rankNarrow004Row3_checked : rankNarrow004Row3.length=126 ∧
    denseBounds rankNarrow004Row3 geometryUnitLower=rankNarrow004Bound3 ∧
    denseMass rankNarrow004Row3 geometryUnitBasisMass=rankNarrow004Mass3 := by decide +kernel
theorem rankNarrow004Row4_checked : rankNarrow004Row4.length=126 ∧
    denseBounds rankNarrow004Row4 geometryUnitLower=rankNarrow004Bound4 ∧
    denseMass rankNarrow004Row4 geometryUnitBasisMass=rankNarrow004Mass4 := by decide +kernel
theorem rankNarrow004Source_checked : densePolynomial rankNarrow004Row0 geometryUnitBasis=rankNarrow004Source := by decide +kernel
theorem rankNarrow004Derivative0_checked : derivative rankNarrow004Source 0=densePolynomial rankNarrow004Row1 geometryUnitBasis := by decide +kernel
theorem rankNarrow004Derivative1_checked : derivative rankNarrow004Source 1=densePolynomial rankNarrow004Row2 geometryUnitBasis := by decide +kernel
theorem rankNarrow004Derivative2_checked : derivative rankNarrow004Source 2=densePolynomial rankNarrow004Row3 geometryUnitBasis := by decide +kernel
theorem rankNarrow004Derivative3_checked : derivative rankNarrow004Source 3=densePolynomial rankNarrow004Row4 geometryUnitBasis := by decide +kernel
theorem rankNarrow004Sign_checked : rankNarrow004SignCheck=true := by decide +kernel

theorem rankNarrow005Row0_checked : rankNarrow005Row0.length=126 ∧
    denseBounds rankNarrow005Row0 geometryUnitLower=rankNarrow005Bound0 ∧
    denseMass rankNarrow005Row0 geometryUnitBasisMass=rankNarrow005Mass0 := by decide +kernel
theorem rankNarrow005Row1_checked : rankNarrow005Row1.length=126 ∧
    denseBounds rankNarrow005Row1 geometryUnitLower=rankNarrow005Bound1 ∧
    denseMass rankNarrow005Row1 geometryUnitBasisMass=rankNarrow005Mass1 := by decide +kernel
theorem rankNarrow005Row2_checked : rankNarrow005Row2.length=126 ∧
    denseBounds rankNarrow005Row2 geometryUnitLower=rankNarrow005Bound2 ∧
    denseMass rankNarrow005Row2 geometryUnitBasisMass=rankNarrow005Mass2 := by decide +kernel
theorem rankNarrow005Row3_checked : rankNarrow005Row3.length=126 ∧
    denseBounds rankNarrow005Row3 geometryUnitLower=rankNarrow005Bound3 ∧
    denseMass rankNarrow005Row3 geometryUnitBasisMass=rankNarrow005Mass3 := by decide +kernel
theorem rankNarrow005Row4_checked : rankNarrow005Row4.length=126 ∧
    denseBounds rankNarrow005Row4 geometryUnitLower=rankNarrow005Bound4 ∧
    denseMass rankNarrow005Row4 geometryUnitBasisMass=rankNarrow005Mass4 := by decide +kernel
theorem rankNarrow005Source_checked : densePolynomial rankNarrow005Row0 geometryUnitBasis=rankNarrow005Source := by decide +kernel
theorem rankNarrow005Derivative0_checked : derivative rankNarrow005Source 0=densePolynomial rankNarrow005Row1 geometryUnitBasis := by decide +kernel
theorem rankNarrow005Derivative1_checked : derivative rankNarrow005Source 1=densePolynomial rankNarrow005Row2 geometryUnitBasis := by decide +kernel
theorem rankNarrow005Derivative2_checked : derivative rankNarrow005Source 2=densePolynomial rankNarrow005Row3 geometryUnitBasis := by decide +kernel
theorem rankNarrow005Derivative3_checked : derivative rankNarrow005Source 3=densePolynomial rankNarrow005Row4 geometryUnitBasis := by decide +kernel
theorem rankNarrow005Sign_checked : rankNarrow005SignCheck=true := by decide +kernel

end CatalanCore.Uniform.Root.G239.Curve
