module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.NodeSimple

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Polynomial CatalanMeasure.Parametric
open AlgebraicData CatalanCore.Uniform.Decay.Machine.RH

theorem physical_node_second_nonzero {P : Parameters} (d : AlgebraicData P) {z y : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm : z ≠ -1)
    (hG : d.G y z = 0) (hGy : d.Gy y z = 0) (hGt : d.Gt y z = 0)
    (hsecond : d.deltaPolynomial.derivative.derivative.eval z ≠ 0) :
    (familyDiscriminant (physicalCoefficients d)).derivative.derivative.eval z ≠ 0 := by
  obtain ⟨h0,h1⟩ := delta_node_double d hz0 hz1 hzm hG hGy hGt
  rw [physicalDiscriminant_factor, polynomial_product_second_at_double _ _ _ h0 h1]
  apply mul_ne_zero _ hsecond
  have hp : z+1 ≠ 0 := by intro he; apply hzm; linear_combination he
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ (sub_ne_zero.mpr hz1))) hp

theorem physical_node_other_roots_simple {P : Parameters} (d : AlgebraicData P) {z y : ℂ}
    (hG : d.G y z = 0) (hGy : d.Gy y z = 0) (hGt : d.Gt y z = 0)
    (hsecond : (familyDiscriminant (physicalCoefficients d)).derivative.derivative.eval z ≠ 0)
    {v : ℂ} (hv : v ≠ y) (hroot : d.G v z = 0) : d.Gy v z ≠ 0 := by
  have hF : quarticFamily (physicalCoefficients d) = d.GPolynomial := funext (physicalFamily_eq d)
  change (d.GPolynomial z).derivative.eval v ≠ 0
  rw [← physicalFamily_eq d z]
  apply other_roots_simple_of_discriminant_second (physicalCoefficients d) z y
    (by rw [hF]; exact hG) (by rw [hF]; exact hGy) (by rw [hF]; exact hGt)
    hsecond v hv (by rw [hF]; exact hroot)

theorem real_node_away_marks {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) : d.ca ≠ 0 ∧ d.ca ≠ 1 ∧ d.ca ≠ -1 := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  obtain ⟨hc0,hc1⟩ := h.ca_between
  refine ⟨?_,?_,?_⟩ <;> intro he <;> linarith

theorem real_node_discriminant_second {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    (familyDiscriminant (physicalCoefficients d)).derivative.derivative.eval (d.ca : ℂ) ≠ 0 := by
  obtain ⟨h0,h1,hm⟩ := real_node_away_marks h
  exact physical_node_second_nonzero d (by exact_mod_cast h0) (by exact_mod_cast h1)
    (by exact_mod_cast hm) h.nodes.1 h.nodes.2.1 h.nodes.2.2.1 (delta_real_second_nonzero h)

#print axioms physical_node_other_roots_simple
#print axioms real_node_discriminant_second

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
