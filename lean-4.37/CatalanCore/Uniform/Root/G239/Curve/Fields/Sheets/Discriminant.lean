module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Basic
public import CatalanCore.Uniform.Root.G239.Curve.QuarticDiscriminant

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Polynomial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem discriminant_derivative_at_node (a b c d e : ℂ[X]) (z y : ℂ)
    (h0 : a.eval z * y ^ 4 + b.eval z * y ^ 3 + c.eval z * y ^ 2 + d.eval z * y + e.eval z = 0)
    (h1 : 4 * a.eval z * y ^ 3 + 3 * b.eval z * y ^ 2 + 2 * c.eval z * y + d.eval z = 0)
    (ht : a.derivative.eval z * y ^ 4 + b.derivative.eval z * y ^ 3 +
      c.derivative.eval z * y ^ 2 + d.derivative.eval z * y + e.derivative.eval z = 0) :
    (quarticDiscriminant a b c d e).derivative.eval z = 0 := by
  have hd : d.eval z = -4 * a.eval z * y ^ 3 - 3 * b.eval z * y ^ 2 - 2 * c.eval z * y := by
    linear_combination h1
  have he : e.eval z = 3 * a.eval z * y ^ 4 + 2 * b.eval z * y ^ 3 + c.eval z * y ^ 2 := by
    linear_combination h0 - y * h1
  have het : e.derivative.eval z = -a.derivative.eval z * y ^ 4 - b.derivative.eval z * y ^ 3 -
      c.derivative.eval z * y ^ 2 - d.derivative.eval z * y := by
    linear_combination ht
  unfold quarticDiscriminant
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_ofNat, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast,
    Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_zero]
  rw [hd, he, het]
  norm_num <;> ring

#print axioms discriminant_derivative_at_node

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
