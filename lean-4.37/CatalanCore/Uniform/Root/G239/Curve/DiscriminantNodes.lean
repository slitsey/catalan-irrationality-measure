module

public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantPolynomial
public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantMultiplicity
public import CatalanCore.Uniform.Root.G239.Curve.PolynomialDoubleRoot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open Polynomial CatalanMeasure.Parametric

noncomputable def leadingTPolynomial : ℂ[X] := X^3*(X-1)^3*(X+1)
noncomputable def cubicTPolynomial (P : Parameters) : ℂ[X] :=
  -(C ((a2 P-b2 P : ℝ) : ℂ)*X^3*(X-1)^2*(X+1)-
    C ((2*a3 P+b1 P : ℝ) : ℂ)*X^2*(X-1)^3*(X+1))
noncomputable def quadraticTPolynomial {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  X*(X-1)*d.N2Polynomial
noncomputable def physicalDiscriminant {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  quarticDiscriminant leadingTPolynomial (cubicTPolynomial P) d.quadraticTPolynomial
    (-d.N3Polynomial) d.N4Polynomial

theorem physicalDiscriminant_eval {P : Parameters} (d : AlgebraicData P) (t : ℂ) :
    d.physicalDiscriminant.eval t=d.discValue t := by
  simp [physicalDiscriminant,leadingTPolynomial,cubicTPolynomial,quadraticTPolynomial,
    discValue,quarticDiscriminant,N2Polynomial,N3Polynomial,N4Polynomial,N2,N3,N4]

theorem physicalDiscriminant_derivative_zero {P : Parameters} (d : AlgebraicData P) (y t : ℂ)
    (h : d.G y t=0) (hy : d.Gy y t=0) (ht : d.Gt y t=0) :
    d.physicalDiscriminant.derivative.eval t=0 := by
  apply quarticDiscriminant_derivative_zero_of_node leadingTPolynomial (cubicTPolynomial P)
    d.quadraticTPolynomial (-d.N3Polynomial) d.N4Polynomial y t
  · convert h using 1 <;>
      simp [leadingTPolynomial,cubicTPolynomial,quadraticTPolynomial,N2Polynomial,N3Polynomial,
        N4Polynomial,N2,N3,N4,G,GPolynomial] <;> ring
  · rw [Gy_formula] at hy
    convert hy using 1 <;>
      simp [leadingTPolynomial,cubicTPolynomial,quadraticTPolynomial,N2Polynomial,N3Polynomial,N2,N3]
      <;> ring
  · rw [Gt_polynomial] at ht
    have heq : d.GAsTPolynomial y=leadingTPolynomial*C (y^4)+
        cubicTPolynomial P*C (y^3)+d.quadraticTPolynomial*C (y^2)+
        (-d.N3Polynomial)*C y+d.N4Polynomial := by
      unfold GAsTPolynomial leadingTPolynomial cubicTPolynomial quadraticTPolynomial
      ring
    rw [heq] at ht
    simpa only [Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_C,
      mul_zero,add_zero,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] using ht

theorem physicalDiscriminant_factor {P : Parameters} (d : AlgebraicData P) :
    d.physicalDiscriminant=X^6*(X-1)^6*(X+1)*d.deltaPolynomial := by
  have hb : cubicTPolynomial P= -X^2*(X-1)^2*(X+1)*
      (C ((a2 P-b2 P : ℝ) : ℂ)*X-C ((2*a3 P+b1 P : ℝ) : ℂ)*(X-1)) := by
    unfold cubicTPolynomial
    ring
  unfold physicalDiscriminant leadingTPolynomial quadraticTPolynomial deltaPolynomial
  rw [hb]
  exact quarticDiscriminant_scaled X (X-1) (X+1) _ _ _ _

theorem deltaPolynomial_double_of_node {P : Parameters} (d : AlgebraicData P) (y t : ℂ)
    (ht0 : t≠0) (ht1 : t≠1) (htm : t≠-1)
    (h : d.G y t=0) (hy : d.Gy y t=0) (ht : d.Gt y t=0) :
    (X-C t)^2 ∣ d.deltaPolynomial := by
  have hv : d.physicalDiscriminant.eval t=0 := by
    rw [physicalDiscriminant_eval]
    exact discValue_zero_of_multiple d y t h hy
  have hd := physicalDiscriminant_derivative_zero d y t h hy ht
  rw [physicalDiscriminant_factor] at hv hd
  have htp : t+1≠0 := by
    intro hh
    apply htm
    linear_combination hh
  have hf : (X^6*(X-1)^6*(X+1) : ℂ[X]).eval t≠0 := by
    simpa only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
      Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X] using
      mul_ne_zero (mul_ne_zero (pow_ne_zero 6 ht0) (pow_ne_zero 6 (sub_ne_zero.mpr ht1))) htp
  have he := eval_derivative_zero_of_product _ d.deltaPolynomial t hf hv hd
  exact square_dvd_of_eval_derivative_zero _ t he.1 he.2

#print axioms deltaPolynomial_double_of_node

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
