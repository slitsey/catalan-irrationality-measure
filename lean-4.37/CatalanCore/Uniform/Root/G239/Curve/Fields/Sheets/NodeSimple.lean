module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.MultiplicityExact
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.OtherRoots

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open CatalanCore.Uniform.Decay.Machine.RH

open Polynomial CatalanMeasure.Parametric
open AlgebraicData

theorem polynomial_product_second_at_double (k p : ℂ[X]) (z : ℂ)
    (h0 : p.eval z = 0) (h1 : p.derivative.eval z = 0) :
    (k*p).derivative.derivative.eval z = k.eval z*p.derivative.derivative.eval z := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.eval_add,
    Polynomial.eval_mul, h0, h1, mul_zero, zero_add, add_zero]

theorem physical_discriminant_second_nonzero {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    (familyDiscriminant (physicalCoefficients d)).derivative.derivative.eval d.w ≠ 0 := by
  have hw0 := upper_ne_real h.w_im 0
  have hw1 := upper_ne_real h.w_im 1
  have hwm : d.w ≠ -1 := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using upper_ne_real h.w_im (-1)
  obtain ⟨hd0,hd1⟩ := delta_node_double d hw0 hw1 hwm
    h.nodes.2.2.2.1 h.nodes.2.2.2.2.1 h.nodes.2.2.2.2.2
  rw [physicalDiscriminant_factor, polynomial_product_second_at_double _ _ _ hd0 hd1]
  apply mul_ne_zero _ (delta_complex_second_nonzero h)
  have hp : d.w+1 ≠ 0 := by intro he; apply hwm; linear_combination he
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hw0) (pow_ne_zero _ (sub_ne_zero.mpr hw1))) hp

theorem complex_node_other_roots_simple {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {v : ℂ} (hv : v ≠ d.yw) (hroot : d.G v d.w = 0) :
    d.Gy v d.w ≠ 0 := by
  have hF : quarticFamily (physicalCoefficients d) = d.GPolynomial := funext (physicalFamily_eq d)
  change (d.GPolynomial d.w).derivative.eval v ≠ 0
  rw [← physicalFamily_eq d d.w]
  apply other_roots_simple_of_discriminant_second (physicalCoefficients d) d.w d.yw
    (by rw [hF]; exact h.nodes.2.2.2.1)
    (by rw [hF]; exact h.nodes.2.2.2.2.1)
    (by rw [hF]; exact h.nodes.2.2.2.2.2)
    (physical_discriminant_second_nonzero h) v hv
    (by rw [hF]; exact hroot)

#print axioms complex_node_other_roots_simple

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
