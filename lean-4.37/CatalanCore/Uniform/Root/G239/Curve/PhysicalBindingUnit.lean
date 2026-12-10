module

public import CatalanCore.Uniform.Root.G239.Curve.Coefficients
public import CatalanCore.Uniform.Root.G239.Curve.NodePolynomialData
public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomialSound

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100

namespace CatalanCore.Uniform.Root.G239.Curve

theorem nodePhysical000 (z : Fin 10 → ℝ) :
    ListPolynomial.value nodeRawEquation000 (List.ofFn z) =
      (2897022976 : ℝ)*((dataOfCoordinates z).G (z 5) (z 4)).re := by
  norm_num [ListPolynomial.value,ListPolynomial.monomial,nodeRawEquation000,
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

#print axioms nodePhysical000

end CatalanCore.Uniform.Root.G239.Curve
