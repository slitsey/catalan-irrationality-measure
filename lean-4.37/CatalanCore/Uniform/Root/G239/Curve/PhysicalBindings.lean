module

public import CatalanCore.Uniform.Root.G239.Curve.PhysicalBindingUnit
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalDerivatives

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100

namespace CatalanCore.Uniform.Root.G239.Curve

theorem nodePhysical001 (z : Fin 10 → ℝ) :
    ListPolynomial.value nodeRawEquation001 (List.ofFn z) =
      (0xbe8a00 : ℝ)*((dataOfCoordinates z).Gy (z 5) (z 4)).re := by
  rw [AlgebraicData.Gy_formula]
  norm_num [ListPolynomial.value,ListPolynomial.monomial,nodeRawEquation001,
    List.ofFn_succ,AlgebraicData.G,AlgebraicData.GPolynomial,
    AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    AlgebraicData.A0,AlgebraicData.A1,AlgebraicData.A3,
    AlgebraicData.B0,AlgebraicData.B1,AlgebraicData.B4,
    AlgebraicData.C0,AlgebraicData.C2,
    AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,
    AlgebraicData.b1,AlgebraicData.b2,AlgebraicData.beta,
    dataOfCoordinates,CatalanCore.GNV.g239,pow_succ,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  <;> ring

#print axioms nodePhysical001

theorem nodePhysical002 (z : Fin 10 → ℝ) :
    ListPolynomial.value nodeRawEquation002 (List.ofFn z) =
      (0x56568800 : ℝ)*((dataOfCoordinates z).Gt (z 5) (z 4)).re := by
  rw [AlgebraicData.Gt_polynomial]
  norm_num [ListPolynomial.value,ListPolynomial.monomial,nodeRawEquation002,
    List.ofFn_succ,AlgebraicData.G,AlgebraicData.GPolynomial,
    AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    AlgebraicData.A0,AlgebraicData.A1,AlgebraicData.A3,
    AlgebraicData.B0,AlgebraicData.B1,AlgebraicData.B4,
    AlgebraicData.C0,AlgebraicData.C2,
    AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,
    AlgebraicData.b1,AlgebraicData.b2,AlgebraicData.beta,
    dataOfCoordinates,CatalanCore.GNV.g239,pow_succ,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,AlgebraicData.GAsTPolynomial,AlgebraicData.N2Polynomial,
    AlgebraicData.N3Polynomial,AlgebraicData.N4Polynomial,
    Polynomial.derivative_mul,Polynomial.derivative_pow,
    Polynomial.derivative_C_mul,Polynomial.derivative_X_pow]
  <;> ring

#print axioms nodePhysical002

theorem nodePhysical003 (z : Fin 10 → ℝ) :
    ListPolynomial.value nodeRawEquation003 (List.ofFn z) =
      (0xacad1000 : ℝ)*((dataOfCoordinates z).G (dataOfCoordinates z).yw (dataOfCoordinates z).w).re := by
  norm_num [ListPolynomial.value,ListPolynomial.monomial,nodeRawEquation003,
    List.ofFn_succ,AlgebraicData.G,AlgebraicData.GPolynomial,
    AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    AlgebraicData.A0,AlgebraicData.A1,AlgebraicData.A3,
    AlgebraicData.B0,AlgebraicData.B1,AlgebraicData.B4,
    AlgebraicData.C0,AlgebraicData.C2,
    AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,
    AlgebraicData.b1,AlgebraicData.b2,AlgebraicData.beta,
    dataOfCoordinates,CatalanCore.GNV.g239,pow_succ,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  <;> ring

#print axioms nodePhysical003

theorem nodePhysical004 (z : Fin 10 → ℝ) :
    ListPolynomial.value nodeRawEquation004 (List.ofFn z) =
      (0x56568800 : ℝ)*((dataOfCoordinates z).G (dataOfCoordinates z).yw (dataOfCoordinates z).w).im := by
  norm_num [ListPolynomial.value,ListPolynomial.monomial,nodeRawEquation004,
    List.ofFn_succ,AlgebraicData.G,AlgebraicData.GPolynomial,
    AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    AlgebraicData.A0,AlgebraicData.A1,AlgebraicData.A3,
    AlgebraicData.B0,AlgebraicData.B1,AlgebraicData.B4,
    AlgebraicData.C0,AlgebraicData.C2,
    AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,
    AlgebraicData.b1,AlgebraicData.b2,AlgebraicData.beta,
    dataOfCoordinates,CatalanCore.GNV.g239,pow_succ,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  <;> ring

#print axioms nodePhysical004

theorem nodePhysical005 (z : Fin 10 → ℝ) :
    ListPolynomial.value nodeRawEquation005 (List.ofFn z) =
      (0xbe8a00 : ℝ)*((dataOfCoordinates z).Gy (dataOfCoordinates z).yw (dataOfCoordinates z).w).re := by
  rw [AlgebraicData.Gy_formula]
  norm_num [ListPolynomial.value,ListPolynomial.monomial,nodeRawEquation005,
    List.ofFn_succ,AlgebraicData.G,AlgebraicData.GPolynomial,
    AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    AlgebraicData.A0,AlgebraicData.A1,AlgebraicData.A3,
    AlgebraicData.B0,AlgebraicData.B1,AlgebraicData.B4,
    AlgebraicData.C0,AlgebraicData.C2,
    AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,
    AlgebraicData.b1,AlgebraicData.b2,AlgebraicData.beta,
    dataOfCoordinates,CatalanCore.GNV.g239,pow_succ,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  <;> ring

#print axioms nodePhysical005

theorem nodePhysical006 (z : Fin 10 → ℝ) :
    ListPolynomial.value nodeRawEquation006 (List.ofFn z) =
      (0x5f4500 : ℝ)*((dataOfCoordinates z).Gy (dataOfCoordinates z).yw (dataOfCoordinates z).w).im := by
  rw [AlgebraicData.Gy_formula]
  norm_num [ListPolynomial.value,ListPolynomial.monomial,nodeRawEquation006,
    List.ofFn_succ,AlgebraicData.G,AlgebraicData.GPolynomial,
    AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    AlgebraicData.A0,AlgebraicData.A1,AlgebraicData.A3,
    AlgebraicData.B0,AlgebraicData.B1,AlgebraicData.B4,
    AlgebraicData.C0,AlgebraicData.C2,
    AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,
    AlgebraicData.b1,AlgebraicData.b2,AlgebraicData.beta,
    dataOfCoordinates,CatalanCore.GNV.g239,pow_succ,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  <;> ring

#print axioms nodePhysical006

theorem nodePhysical007 (z : Fin 10 → ℝ) :
    ListPolynomial.value nodeRawEquation007 (List.ofFn z) =
      (0x56568800 : ℝ)*((dataOfCoordinates z).Gt (dataOfCoordinates z).yw (dataOfCoordinates z).w).re := by
  rw [AlgebraicData.Gt_polynomial]
  norm_num [ListPolynomial.value,ListPolynomial.monomial,nodeRawEquation007,
    List.ofFn_succ,AlgebraicData.G,AlgebraicData.GPolynomial,
    AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    AlgebraicData.A0,AlgebraicData.A1,AlgebraicData.A3,
    AlgebraicData.B0,AlgebraicData.B1,AlgebraicData.B4,
    AlgebraicData.C0,AlgebraicData.C2,
    AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,
    AlgebraicData.b1,AlgebraicData.b2,AlgebraicData.beta,
    dataOfCoordinates,CatalanCore.GNV.g239,pow_succ,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,AlgebraicData.GAsTPolynomial,AlgebraicData.N2Polynomial,
    AlgebraicData.N3Polynomial,AlgebraicData.N4Polynomial,
    Polynomial.derivative_mul,Polynomial.derivative_pow,
    Polynomial.derivative_C_mul,Polynomial.derivative_X_pow]
  <;> ring

#print axioms nodePhysical007

theorem nodePhysical008 (z : Fin 10 → ℝ) :
    ListPolynomial.value nodeRawEquation008 (List.ofFn z) =
      (0x56568800 : ℝ)*((dataOfCoordinates z).Gt (dataOfCoordinates z).yw (dataOfCoordinates z).w).im := by
  rw [AlgebraicData.Gt_polynomial]
  norm_num [ListPolynomial.value,ListPolynomial.monomial,nodeRawEquation008,
    List.ofFn_succ,AlgebraicData.G,AlgebraicData.GPolynomial,
    AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    AlgebraicData.A0,AlgebraicData.A1,AlgebraicData.A3,
    AlgebraicData.B0,AlgebraicData.B1,AlgebraicData.B4,
    AlgebraicData.C0,AlgebraicData.C2,
    AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,
    AlgebraicData.b1,AlgebraicData.b2,AlgebraicData.beta,
    dataOfCoordinates,CatalanCore.GNV.g239,pow_succ,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,AlgebraicData.GAsTPolynomial,AlgebraicData.N2Polynomial,
    AlgebraicData.N3Polynomial,AlgebraicData.N4Polynomial,
    Polynomial.derivative_mul,Polynomial.derivative_pow,
    Polynomial.derivative_C_mul,Polynomial.derivative_X_pow]
  <;> ring

#print axioms nodePhysical008

end CatalanCore.Uniform.Root.G239.Curve
