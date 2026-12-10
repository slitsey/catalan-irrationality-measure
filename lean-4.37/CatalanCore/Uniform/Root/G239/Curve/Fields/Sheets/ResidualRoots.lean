module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.OtherRoots
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.ResidualQuadratic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Polynomial

theorem quartic_node_two_other_roots (c : Fin 5 → ℂ[X]) (z y : ℂ)
    (hdeg : (quarticFamily c z).natDegree = 4)
    (h0 : (quarticFamily c z).eval y = 0) (hy : (quarticFamily c z).derivative.eval y = 0)
    (ht : deriv (fun t => (quarticFamily c t).eval y) z = 0)
    (hD : (familyDiscriminant c).derivative.derivative.eval z ≠ 0) :
    ∃ v u : ℂ, v ≠ u ∧ v ≠ y ∧ u ≠ y ∧
      (quarticFamily c z).eval v = 0 ∧ (quarticFamily c z).eval u = 0 := by
  let q := translatedCoefficients c y
  obtain ⟨hq0,hq1,hqt⟩ := translated_node_coefficients c z y h0 hy ht
  have hDq : (familyDiscriminant q).derivative.derivative.eval z ≠ 0 := by
    simpa only [q, translated_discriminant] using hD
  have hsecond := discriminant_second_derivative_at_zero_node (q 4) (q 3) (q 2) (q 1) (q 0)
    z hq0 hq1 hqt
  have hC : (q 2).eval z ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_mul] at hsecond
    exact hDq hsecond
  have hdisc : (q 3).eval z ^ 2-4*(q 4).eval z*(q 2).eval z ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_mul] at hsecond
    exact hDq hsecond
  have hp : quarticFamily c z ≠ 0 := by
    intro he; rw [he, natDegree_zero] at hdeg; norm_num at hdeg
  have hA : (q 4).eval z ≠ 0 := by
    have he := leadingCoeff_ne_zero.mpr hp
    rw [Polynomial.leadingCoeff, hdeg] at he
    simpa [q, translatedCoefficients, quarticFamily] using he
  obtain ⟨r,s,hrs,hr,hs,hr0,hs0⟩ := two_distinct_nonzero_quadratic_roots
    ((q 4).eval z) ((q 3).eval z) ((q 2).eval z) hA hC hdisc
  have hroot (t : ℂ) (ht0 : (q 4).eval z*t^2+(q 3).eval z*t+(q 2).eval z=0) :
      (quarticFamily c z).eval (y+t)=0 := by
    rw [← translated_family_eval]
    change (quarticFamily q z).eval t=0
    rw [quarticFamily_eval,hq0,hq1]
    linear_combination t^2*ht0
  refine ⟨y+r,y+s,?_,?_,?_,hroot r hr0,hroot s hs0⟩
  · exact fun he => hrs (add_left_cancel he)
  · intro he; apply hr; linear_combination he
  · intro he; apply hs; linear_combination he

#print axioms quartic_node_two_other_roots

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
