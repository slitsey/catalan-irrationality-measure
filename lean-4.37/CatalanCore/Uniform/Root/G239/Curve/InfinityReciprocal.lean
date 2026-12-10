module

public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantNodes
public import CatalanCore.Uniform.Root.G239.Curve.ReflectPoleMonomial

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open Polynomial CatalanMeasure.Parametric

noncomputable def infinityTLeading : ℂ[X] := (1-X)^3*(1+X)
noncomputable def infinityTCubic (P : Parameters) : ℂ[X] :=
  -(C ((a2 P-b2 P : ℝ) : ℂ)*(1-X)^2*(1+X)-
    C ((2*a3 P+b1 P : ℝ) : ℂ)*(1-X)^3*(1+X))
noncomputable def infinityTQuadratic {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  (1-X)*(C ((A0 P : ℝ) : ℂ)*X^3+C (d.A1 : ℂ)*X^2+C (d.v 0 : ℂ)*X+C ((A3 P : ℝ) : ℂ))
noncomputable def infinityTLinear {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  -(C ((B0 P : ℝ) : ℂ)*X^4+C (d.B1 : ℂ)*X^3+C (d.v 1 : ℂ)*X^2+
    C (d.v 2 : ℂ)*X+C ((B4 P : ℝ) : ℂ))
noncomputable def infinityTConstant {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  C (d.C0 : ℂ)*X^3+C (d.v 3 : ℂ)*X^2+C (d.C2 : ℂ)*X

theorem reflect_C_mul_X {R : Type*} [Semiring R] (N : ℕ) (c : R) :
    Polynomial.reflect N (C c*X)=C c*X^(Polynomial.revAt N 1) := by
  simpa only [pow_one] using (Polynomial.reflect_C_mul_X_pow N 1 (c := c))

theorem reflect_X_weight {R : Type*} [Semiring R] (N : ℕ) :
    Polynomial.reflect N (X : R[X])=X^(Polynomial.revAt N 1) := by
  simpa only [pow_one] using (Polynomial.reflect_monomial (R := R) N 1)

theorem leadingT_reflect : Polynomial.reflect 7 leadingTPolynomial=infinityTLeading := by
  simpa only [leadingTPolynomial,infinityTLeading,pow_one] using
    (reflect_pole_monomial (R := ℂ) 3 3 1)

theorem cubicT_reflect (P : Parameters) :
    Polynomial.reflect 6 (cubicTPolynomial P)=infinityTCubic P := by
  have h1 : Polynomial.reflect 6 ((X : ℂ[X])^3*(X-1)^2*(X+1))=(1-X)^2*(1+X) := by
    simpa only [pow_one] using (reflect_pole_monomial (R := ℂ) 3 2 1)
  have h2 : Polynomial.reflect 6 ((X : ℂ[X])^2*(X-1)^3*(X+1))=(1-X)^3*(1+X) := by
    simpa only [pow_one] using (reflect_pole_monomial (R := ℂ) 2 3 1)
  have hb : cubicTPolynomial P= -(C ((a2 P-b2 P : ℝ) : ℂ)*(X^3*(X-1)^2*(X+1))-
      C ((2*a3 P+b1 P : ℝ) : ℂ)*(X^2*(X-1)^3*(X+1))) := by
    unfold cubicTPolynomial
    ring
  rw [hb,Polynomial.reflect_neg,Polynomial.reflect_sub,Polynomial.reflect_C_mul,
    Polynomial.reflect_C_mul,h1,h2]
  unfold infinityTCubic
  ring

theorem quadraticT_reflect {P : Parameters} (d : AlgebraicData P) :
    Polynomial.reflect 5 d.quadraticTPolynomial=d.infinityTQuadratic := by
  have hp : Polynomial.reflect 2 (X*(X-1) : ℂ[X])=1-X := by
    simpa only [pow_one,pow_zero,mul_one] using (reflect_pole_monomial (R := ℂ) 1 1 0)
  have hN : Polynomial.reflect 3 d.N2Polynomial=
      C ((A0 P : ℝ) : ℂ)*X^3+C (d.A1 : ℂ)*X^2+C (d.v 0 : ℂ)*X+C ((A3 P : ℝ) : ℂ) := by
    norm_num [N2Polynomial,Polynomial.reflect_add,Polynomial.reflect_C_mul_X_pow,
      reflect_C_mul_X,reflect_X_weight,Polynomial.reflect_C,Polynomial.revAt_le]
  unfold quadraticTPolynomial infinityTQuadratic
  rw [Polynomial.reflect_mul (F := 2) (G := 3) (X*(X-1)) d.N2Polynomial (by compute_degree)
    (by unfold N2Polynomial; compute_degree),hp,hN]

theorem linearT_reflect {P : Parameters} (d : AlgebraicData P) :
    Polynomial.reflect 4 (-d.N3Polynomial)=d.infinityTLinear := by
  norm_num [N3Polynomial,infinityTLinear,Polynomial.reflect_neg,Polynomial.reflect_add,
    Polynomial.reflect_C_mul_X_pow,reflect_C_mul_X,reflect_X_weight,Polynomial.reflect_C,Polynomial.revAt_le]

theorem constantT_reflect {P : Parameters} (d : AlgebraicData P) :
    Polynomial.reflect 3 d.N4Polynomial=d.infinityTConstant := by
  norm_num [N4Polynomial,infinityTConstant,Polynomial.reflect_add,
    Polynomial.reflect_C_mul_X_pow,reflect_C_mul_X,reflect_X_weight,Polynomial.reflect_C,Polynomial.revAt_le]

theorem infinityCoefficient_relation (P : Parameters) (hn : 0<P.n0) :
    a2 P-b2 P-(2*a3 P+b1 P)= -a1 P-2*beta P := by
  have hnr : (P.n0 : ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold a1 a2 a3 beta b1 b2
  field_simp [hnr]
  ring

#print axioms quadraticT_reflect
#print axioms infinityCoefficient_relation

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
