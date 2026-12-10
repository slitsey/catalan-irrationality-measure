module

public import CatalanCore.Uniform.Root.G239.Curve.PhysicalDerivatives
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalSymmetry

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open CatalanMeasure.Parametric Polynomial

theorem Gy_conj {P : Parameters} (d : AlgebraicData P) (y t : ℂ) :
    d.Gy (star y) (star t)=star (d.Gy y t) := by
  simp [Gy_formula,N2,N3]

theorem Gy_real {P : Parameters} (d : AlgebraicData P) (y t : ℝ) :
    (d.Gy y t).im=0 := by
  have h : d.Gy y t=star (d.Gy y t) := by
    simpa using Gy_conj d (y : ℂ) (t : ℂ)
  have hi := congrArg Complex.im h
  simp at hi
  linarith

theorem Gt_conj {P : Parameters} (d : AlgebraicData P) (y t : ℂ) :
    d.Gt (star y) (star t)=star (d.Gt y t) := by
  simp [Gt_polynomial,GAsTPolynomial,N2Polynomial,N3Polynomial,N4Polynomial,
    Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow]

theorem Gt_real {P : Parameters} (d : AlgebraicData P) (y t : ℝ) :
    (d.Gt y t).im=0 := by
  have h : d.Gt y t=star (d.Gt y t) := by
    simpa using Gt_conj d (y : ℂ) (t : ℂ)
  have hi := congrArg Complex.im h
  simp at hi
  linarith

#print axioms Gy_real
#print axioms Gt_real

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
