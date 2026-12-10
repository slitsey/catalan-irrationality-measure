module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.QuarticFamily

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Polynomial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem discriminant_translation {R : Type*} [CommRing R] (a b c d e y : R) :
    quarticDiscriminant a b c d e =
      quarticDiscriminant a (4*a*y+b) (6*a*y^2+3*b*y+c)
        (4*a*y^3+3*b*y^2+2*c*y+d) (a*y^4+b*y^3+c*y^2+d*y+e) := by
  unfold quarticDiscriminant
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem discriminant_second_derivative_at_zero_node (a b c d e : ℂ[X]) (z : ℂ)
    (h0 : e.eval z = 0) (h1 : d.eval z = 0) (ht : e.derivative.eval z = 0) :
    (quarticDiscriminant a b c d e).derivative.derivative.eval z =
      2*(c.eval z)^2*((b.eval z)^2-4*a.eval z*c.eval z)*
        ((d.derivative.eval z)^2-2*c.eval z*e.derivative.derivative.eval z) := by
  unfold quarticDiscriminant
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_ofNat, Polynomial.derivative_C,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_zero]
  rw [h0,h1,ht]
  norm_num <;> ring

#print axioms discriminant_translation
#print axioms discriminant_second_derivative_at_zero_node

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
