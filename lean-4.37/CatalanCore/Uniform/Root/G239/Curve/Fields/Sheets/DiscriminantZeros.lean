module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.DiscriminantFactors
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.DiscriminantDegree

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Polynomial CatalanMeasure.Parametric
open AlgebraicData

theorem physicalDiscriminant_node {P : Parameters} (d : AlgebraicData P) {z y : ℂ}
    (hG : d.G y z = 0) (hGy : d.Gy y z = 0) (hGt : d.Gt y z = 0) :
    (familyDiscriminant (physicalCoefficients d)).eval z = 0 ∧
      (familyDiscriminant (physicalCoefficients d)).derivative.eval z = 0 := by
  have hF : quarticFamily (physicalCoefficients d) = d.GPolynomial := funext (physicalFamily_eq d)
  apply familyDiscriminant_node (physicalCoefficients d) z y
  · rw [hF]
    exact hG
  · rw [hF]
    exact hGy
  · rw [hF]
    exact hGt

theorem delta_node_double {P : Parameters} (d : AlgebraicData P) {z y : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm : z ≠ -1)
    (hG : d.G y z = 0) (hGy : d.Gy y z = 0) (hGt : d.Gt y z = 0) :
    d.deltaPolynomial.eval z = 0 ∧ d.deltaPolynomial.derivative.eval z = 0 := by
  obtain ⟨h0, h1⟩ := physicalDiscriminant_node d hG hGy hGt
  let K : ℂ[X] := X ^ 6 * (X - 1) ^ 6 * (X + 1)
  apply polynomial_double_factor _ d.deltaPolynomial K z (physicalDiscriminant_factor d) ?_ h0 h1
  have hp : z + 1 ≠ 0 := by intro he; apply hzm; linear_combination he
  simp only [K, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ (sub_ne_zero.mpr hz1))) hp

theorem delta_zero_double {P : Parameters} (d : AlgebraicData P)
    (h : OrdinaryLocalNode d.zeroPolynomial (-a3 P) 0) :
    d.deltaPolynomial.eval 0 = 0 ∧ d.deltaPolynomial.derivative.eval 0 = 0 := by
  have hF : quarticFamily (zeroCoefficients d) = d.zeroPolynomial := funext (zeroFamily_eq d)
  have hc : OrdinaryLocalNode (quarticFamily (zeroCoefficients d)) (-a3 P) 0 := by rw [hF]; exact h
  obtain ⟨h0, h1⟩ := familyDiscriminant_node (zeroCoefficients d) 0 (-a3 P) hc.1 hc.2.1 hc.2.2.1
  exact polynomial_double_factor _ d.deltaPolynomial ((X - 1) ^ 6 * (X + 1)) 0
    (zeroDiscriminant_factor d) (by norm_num) h0 h1

theorem delta_one_root {P : Parameters} (d : AlgebraicData P)
    (h : SimpleLocalBranch d.onePolynomial (a2 P / 2) 1) : d.deltaPolynomial.eval 1 = 0 := by
  have hF : quarticFamily (oneCoefficients d) = d.onePolynomial := funext (oneFamily_eq d)
  have hc : SimpleLocalBranch (quarticFamily (oneCoefficients d)) (a2 P / 2) 1 := by rw [hF]; exact h
  have h0 := familyDiscriminant_zero (oneCoefficients d) 1 (a2 P / 2) hc.1 hc.2.1
  rw [oneDiscriminant_factor, Polynomial.eval_mul] at h0
  have hk : (X ^ 6 * (X + 1) : ℂ[X]).eval 1 ≠ 0 := by norm_num
  exact (mul_eq_zero.mp h0).resolve_left hk

#print axioms delta_node_double
#print axioms delta_zero_double
#print axioms delta_one_root

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
