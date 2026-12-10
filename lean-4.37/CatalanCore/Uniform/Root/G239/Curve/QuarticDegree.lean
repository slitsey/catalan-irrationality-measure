module

public import CatalanCore.Uniform.Root.G239.Curve.Coefficients

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open Polynomial CatalanMeasure.Parametric

theorem GPolynomial_degree {P : Parameters} (d : AlgebraicData P) (t : ℂ)
    (ht0 : t≠0) (ht1 : t≠1) (htm : t≠-1) : (d.GPolynomial t).natDegree=4 := by
  have htp : t+1≠0 := by
    intro hh
    apply htm
    linear_combination hh
  have hlead : t^3*(t-1)^3*(t+1)≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ht0) (pow_ne_zero 3 (sub_ne_zero.mpr ht1))) htp
  unfold GPolynomial
  compute_degree!
  exact ⟨⟨ht0,sub_ne_zero.mpr ht1⟩,htp⟩

#print axioms GPolynomial_degree

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
