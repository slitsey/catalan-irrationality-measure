module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Discriminant

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Polynomial CatalanMeasure.Parametric

noncomputable def quarticFamily (c : Fin 5 → ℂ[X]) (z : ℂ) : ℂ[X] :=
  C ((c 4).eval z) * X ^ 4 + C ((c 3).eval z) * X ^ 3 + C ((c 2).eval z) * X ^ 2 +
    C ((c 1).eval z) * X + C ((c 0).eval z)

noncomputable def familyDiscriminant (c : Fin 5 → ℂ[X]) : ℂ[X] :=
  quarticDiscriminant (c 4) (c 3) (c 2) (c 1) (c 0)

noncomputable def familySlice (c : Fin 5 → ℂ[X]) (r : ℂ) : ℂ[X] :=
  c 4 * C (r ^ 4) + c 3 * C (r ^ 3) + c 2 * C (r ^ 2) + c 1 * C r + c 0

theorem quarticFamily_eval (c : Fin 5 → ℂ[X]) (z r : ℂ) :
    (quarticFamily c z).eval r = (c 4).eval z * r ^ 4 + (c 3).eval z * r ^ 3 +
      (c 2).eval z * r ^ 2 + (c 1).eval z * r + (c 0).eval z := by
  simp only [quarticFamily, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]

theorem quarticFamily_derivative (c : Fin 5 → ℂ[X]) (z r : ℂ) :
    (quarticFamily c z).derivative.eval r = 4 * (c 4).eval z * r ^ 3 + 3 * (c 3).eval z * r ^ 2 +
      2 * (c 2).eval z * r + (c 1).eval z := by
  simp only [quarticFamily, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero, Nat.reduceSub, Nat.cast_ofNat, pow_zero, pow_one,
    mul_one, add_zero]
  ring

theorem familySlice_eval (c : Fin 5 → ℂ[X]) (r z : ℂ) : (familySlice c r).eval z = (quarticFamily c z).eval r := by
  simp only [familySlice, quarticFamily, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]

theorem quarticFamily_parameter (c : Fin 5 → ℂ[X]) (z r : ℂ) :
    deriv (fun t => (quarticFamily c t).eval r) z =
      (c 4).derivative.eval z * r ^ 4 + (c 3).derivative.eval z * r ^ 3 +
      (c 2).derivative.eval z * r ^ 2 + (c 1).derivative.eval z * r + (c 0).derivative.eval z := by
  have he : (fun t => (quarticFamily c t).eval r) = fun t => (familySlice c r).eval t := by
    funext t
    exact (familySlice_eval c r t).symm
  rw [he, Polynomial.deriv]
  simp only [familySlice, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C]

theorem familyDiscriminant_zero (c : Fin 5 → ℂ[X]) (z r : ℂ)
    (h0 : (quarticFamily c z).eval r = 0) (h1 : (quarticFamily c z).derivative.eval r = 0) :
    (familyDiscriminant c).eval z = 0 := by
  rw [quarticFamily_eval] at h0
  rw [quarticFamily_derivative] at h1
  simpa only [familyDiscriminant, quarticDiscriminant, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat] using
      quarticDiscriminant_zero_of_double _ _ _ _ _ r h0 h1

theorem familyDiscriminant_node (c : Fin 5 → ℂ[X]) (z r : ℂ)
    (h0 : (quarticFamily c z).eval r = 0) (h1 : (quarticFamily c z).derivative.eval r = 0)
    (ht : deriv (fun t => (quarticFamily c t).eval r) z = 0) :
    (familyDiscriminant c).eval z = 0 ∧ (familyDiscriminant c).derivative.eval z = 0 := by
  refine ⟨familyDiscriminant_zero c z r h0 h1, ?_⟩
  rw [quarticFamily_eval] at h0
  rw [quarticFamily_derivative] at h1
  rw [quarticFamily_parameter] at ht
  exact discriminant_derivative_at_node _ _ _ _ _ z r h0 h1 ht

#print axioms familyDiscriminant_node

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
