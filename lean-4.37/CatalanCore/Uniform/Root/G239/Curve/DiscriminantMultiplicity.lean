module

public import CatalanCore.Uniform.Root.G239.Curve.QuarticDiscriminant

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CatalanCore.Uniform.Root.G239.Curve

open Polynomial

theorem quarticDiscriminant_derivative_zero_of_node {K : Type*} [Field K]
    (A B C₁ D E : K[X]) (y t : K)
    (h : A.eval t*y^4+B.eval t*y^3+C₁.eval t*y^2+D.eval t*y+E.eval t=0)
    (hy : 4*A.eval t*y^3+3*B.eval t*y^2+2*C₁.eval t*y+D.eval t=0)
    (ht : A.derivative.eval t*y^4+B.derivative.eval t*y^3+
      C₁.derivative.eval t*y^2+D.derivative.eval t*y+E.derivative.eval t=0) :
    (quarticDiscriminant A B C₁ D E).derivative.eval t=0 := by
  have hd : D.eval t= -4*A.eval t*y^3-3*B.eval t*y^2-2*C₁.eval t*y := by
    linear_combination hy
  have he : E.eval t=3*A.eval t*y^4+2*B.eval t*y^3+C₁.eval t*y^2 := by
    linear_combination h-y*hy
  have het : E.derivative.eval t= -A.derivative.eval t*y^4-B.derivative.eval t*y^3-
      C₁.derivative.eval t*y^2-D.derivative.eval t*y := by
    linear_combination ht
  simp [quarticDiscriminant,Polynomial.derivative_mul,Polynomial.derivative_pow,hd,he,het]
  <;> ring

#print axioms quarticDiscriminant_derivative_zero_of_node

end CatalanCore.Uniform.Root.G239.Curve
