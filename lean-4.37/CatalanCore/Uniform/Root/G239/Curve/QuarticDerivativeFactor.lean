module
public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantMultiplicity
@[expose] public section
set_option autoImplicit false
set_option profiler true
namespace CatalanCore.Uniform.Root.G239.Curve
open Polynomial
theorem quarticDiscriminant_derivative_factor (A B C₁ D E : ℂ[X]) (y t : ℂ)
    (h : A.eval t*y^4+B.eval t*y^3+C₁.eval t*y^2+D.eval t*y+E.eval t = 0)
    (hy : 4*A.eval t*y^3+3*B.eval t*y^2+2*C₁.eval t*y+D.eval t = 0) :
    2*(quarticDiscriminant A B C₁ D E).derivative.eval t =
      -(12*A.eval t*y^2+6*B.eval t*y+2*C₁.eval t)^3 *
      (B.eval t^2-4*A.eval t*C₁.eval t-4*A.eval t*B.eval t*y-8*A.eval t^2*y^2) *
      (A.derivative.eval t*y^4+B.derivative.eval t*y^3+
        C₁.derivative.eval t*y^2+D.derivative.eval t*y+E.derivative.eval t) := by
  have hd : D.eval t = -4*A.eval t*y^3-3*B.eval t*y^2-2*C₁.eval t*y := by
    linear_combination hy
  have he : E.eval t = 3*A.eval t*y^4+2*B.eval t*y^3+C₁.eval t*y^2 := by
    linear_combination h-y*hy
  simp [quarticDiscriminant,Polynomial.derivative_mul,Polynomial.derivative_pow,hd,he]
  <;> ring
#print axioms quarticDiscriminant_derivative_factor
end CatalanCore.Uniform.Root.G239.Curve
