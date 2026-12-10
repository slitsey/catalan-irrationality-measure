module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Translation

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Polynomial

theorem translated_family_derivative (c : Fin 5 → ℂ[X]) (y z r : ℂ) :
    (quarticFamily (translatedCoefficients c y) z).derivative.eval r =
      (quarticFamily c z).derivative.eval (y+r) := by
  simp [quarticFamily_derivative, translatedCoefficients, familySlice,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  ring

theorem translated_node_coefficients (c : Fin 5 → ℂ[X]) (z y : ℂ)
    (h0 : (quarticFamily c z).eval y = 0) (hy : (quarticFamily c z).derivative.eval y = 0)
    (ht : deriv (fun t => (quarticFamily c t).eval y) z = 0) :
    ((translatedCoefficients c y) 0).eval z = 0 ∧
      ((translatedCoefficients c y) 1).eval z = 0 ∧
      ((translatedCoefficients c y) 0).derivative.eval z = 0 := by
  refine ⟨?_,?_,?_⟩
  · change (familySlice c y).eval z = 0
    rw [familySlice_eval]; exact h0
  · change (4*c 4*C (y^3)+3*c 3*C (y^2)+2*c 2*C y+c 1).eval z = 0
    simpa [quarticFamily_derivative, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow] using hy
  · have he : (fun t => (quarticFamily c t).eval y) = fun t => (familySlice c y).eval t :=
      funext (fun t => (familySlice_eval c y t).symm)
    rw [he, Polynomial.deriv] at ht
    exact ht

theorem other_roots_simple_of_residual_discriminant (c : Fin 5 → ℂ[X]) (z y : ℂ)
    (h0 : (quarticFamily c z).eval y = 0) (hy : (quarticFamily c z).derivative.eval y = 0)
    (hDval : ((translatedCoefficients c y) 3).eval z ^ 2 -
      4*((translatedCoefficients c y) 4).eval z*((translatedCoefficients c y) 2).eval z ≠ 0) :
    ∀ v : ℂ, v ≠ y → (quarticFamily c z).eval v = 0 →
      (quarticFamily c z).derivative.eval v ≠ 0 := by
  let q := translatedCoefficients c y
  have hq0 : (q 0).eval z = 0 := by
    change (familySlice c y).eval z = 0
    rw [familySlice_eval]; exact h0
  have hq1 : (q 1).eval z = 0 := by
    change (4*c 4*C (y^3)+3*c 3*C (y^2)+2*c 2*C y+c 1).eval z = 0
    simpa [quarticFamily_derivative,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow] using hy
  intro v hv hvr hvd
  have hv0 : v-y ≠ 0 := sub_ne_zero.mpr hv
  have hev : y+(v-y)=v := by ring
  have hr : (quarticFamily q z).eval (v-y) = 0 := by
    rw [translated_family_eval]
    simpa only [hev] using hvr
  have hd : (quarticFamily q z).derivative.eval (v-y) = 0 := by
    rw [translated_family_derivative]
    simpa only [hev] using hvd
  rw [quarticFamily_eval,hq0,hq1] at hr
  rw [quarticFamily_derivative,hq1] at hd
  simp only [zero_mul,add_zero] at hr hd
  exact hDval (other_multiple_root_forces_quadratic_discriminant _ _ _ _ hv0 hr hd)

theorem other_roots_simple_of_discriminant_second (c : Fin 5 → ℂ[X]) (z y : ℂ)
    (h0 : (quarticFamily c z).eval y = 0) (hy : (quarticFamily c z).derivative.eval y = 0)
    (ht : deriv (fun t => (quarticFamily c t).eval y) z = 0)
    (hD : (familyDiscriminant c).derivative.derivative.eval z ≠ 0) :
    ∀ v : ℂ, v ≠ y → (quarticFamily c z).eval v = 0 →
      (quarticFamily c z).derivative.eval v ≠ 0 := by
  let q := translatedCoefficients c y
  have hq0 : (q 0).eval z = 0 := by
    change (familySlice c y).eval z = 0
    rw [familySlice_eval]; exact h0
  have hq1 : (q 1).eval z = 0 := by
    change (4*c 4*C (y^3)+3*c 3*C (y^2)+2*c 2*C y+c 1).eval z = 0
    simpa [quarticFamily_derivative, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow] using hy
  have hqt : (q 0).derivative.eval z = 0 := by
    have he : (fun t => (quarticFamily c t).eval y) = fun t => (familySlice c y).eval t :=
      funext (fun t => (familySlice_eval c y t).symm)
    rw [he, Polynomial.deriv] at ht
    exact ht
  have hDq : (familyDiscriminant q).derivative.derivative.eval z ≠ 0 := by
    simpa only [q, translated_discriminant] using hD
  have hDval : (q 3).eval z ^ 2 - 4*(q 4).eval z*(q 2).eval z ≠ 0 := by
    intro hh
    have he := discriminant_second_derivative_at_zero_node (q 4) (q 3) (q 2) (q 1) (q 0)
      z hq0 hq1 hqt
    rw [hh, mul_zero, zero_mul] at he
    exact hDq he
  exact other_roots_simple_of_residual_discriminant c z y h0 hy hDval

#print axioms other_roots_simple_of_discriminant_second

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
