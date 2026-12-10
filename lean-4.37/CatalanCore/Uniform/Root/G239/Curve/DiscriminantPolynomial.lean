module

public import CatalanCore.Uniform.Root.G239.Curve.QuarticDiscriminant
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalDerivatives

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open Polynomial CatalanMeasure.Parametric

noncomputable def deltaPolynomial {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  reducedDiscriminant X (X-1) (X+1)
    (C ((a2 P-b2 P : ℝ) : ℂ)*X-C ((2*a3 P+b1 P : ℝ) : ℂ)*(X-1))
    d.N2Polynomial d.N3Polynomial d.N4Polynomial

noncomputable def discValue {P : Parameters} (d : AlgebraicData P) (t : ℂ) : ℂ :=
  quarticDiscriminant (t^3*(t-1)^3*(t+1))
    (-(((a2 P-b2 P : ℝ) : ℂ)*t^3*(t-1)^2*(t+1)-
      ((2*a3 P+b1 P : ℝ) : ℂ)*t^2*(t-1)^3*(t+1)))
    (t*(t-1)*d.N2 t) (-d.N3 t) (d.N4 t)

theorem deltaPolynomial_eval {P : Parameters} (d : AlgebraicData P) (t : ℂ) :
    d.deltaPolynomial.eval t = reducedDiscriminant t (t-1) (t+1)
      (((a2 P-b2 P : ℝ) : ℂ)*t-((2*a3 P+b1 P : ℝ) : ℂ)*(t-1))
      (d.N2 t) (d.N3 t) (d.N4 t) := by
  simp [deltaPolynomial,reducedDiscriminant,N2Polynomial,N3Polynomial,N4Polynomial,N2,N3,N4]

theorem discValue_factor {P : Parameters} (d : AlgebraicData P) (t : ℂ) :
    d.discValue t=t^6*(t-1)^6*(t+1)*d.deltaPolynomial.eval t := by
  rw [deltaPolynomial_eval]
  unfold discValue
  have hb : -(((a2 P-b2 P : ℝ) : ℂ)*t^3*(t-1)^2*(t+1)-
      ((2*a3 P+b1 P : ℝ) : ℂ)*t^2*(t-1)^3*(t+1)) =
      -t^2*(t-1)^2*(t+1)*
        (((a2 P-b2 P : ℝ) : ℂ)*t-((2*a3 P+b1 P : ℝ) : ℂ)*(t-1)) := by ring
  rw [hb]
  exact quarticDiscriminant_scaled t (t-1) (t+1) _ _ _ _

theorem discValue_zero_of_multiple {P : Parameters} (d : AlgebraicData P) (y t : ℂ)
    (h : d.G y t=0) (hy : d.Gy y t=0) : d.discValue t=0 := by
  apply quarticDiscriminant_zero_of_double _ _ _ _ _ y
  · simp only [G,GPolynomial,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X] at h
    linear_combination h
  · rw [Gy_formula] at hy
    linear_combination hy

theorem deltaPolynomial_zero_of_multiple {P : Parameters} (d : AlgebraicData P) (y t : ℂ)
    (ht0 : t≠0) (ht1 : t≠1) (htm : t≠-1)
    (h : d.G y t=0) (hy : d.Gy y t=0) : d.deltaPolynomial.eval t=0 := by
  have hd := discValue_zero_of_multiple d y t h hy
  rw [discValue_factor] at hd
  have hm : t+1≠0 := by
    intro hh
    apply htm
    linear_combination hh
  exact (mul_eq_zero.mp hd).resolve_left
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ (sub_ne_zero.mpr ht1))) hm)

#print axioms discValue_factor
#print axioms deltaPolynomial_zero_of_multiple

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
