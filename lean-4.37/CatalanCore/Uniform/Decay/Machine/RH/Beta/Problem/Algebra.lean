module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Matrix

/-- The coefficients representing evaluation of the column polynomials. -/
noncomputable def coefficients (p : Tuple) (t k ξ : ℂ) : Fin p.n → ℂ :=
  (fun c : Fin p.n => ξ ^ (c : ℕ)) ᵥ* (A p t k)⁻¹

theorem coefficients_pairing {p : Tuple} {t k : ℂ} (hD : D p t k ≠ 0) (ξ : ℂ) :
    coefficients p t k ξ ᵥ* A p t k = fun c : Fin p.n => ξ ^ (c : ℕ) := by
  rw [coefficients, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD), Matrix.vecMul_one]

theorem row_eq_of_pairing_eq {p : Tuple} {t k : ℂ} (hD : D p t k ≠ 0)
    {x y : Fin p.n → ℂ} (h : x ᵥ* A p t k = y ᵥ* A p t k) : x = y := by
  have H := congrArg (fun v => v ᵥ* (A p t k)⁻¹) h
  simpa only [Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD), Matrix.vecMul_one] using H

theorem row_eq_zero_of_pairing_eq_zero {p : Tuple} {t k : ℂ} (hD : D p t k ≠ 0)
    {x : Fin p.n → ℂ} (h : x ᵥ* A p t k = 0) : x = 0 := by
  apply row_eq_of_pairing_eq hD
  simpa using h

theorem kernel_eq_sum_coefficients (p : Tuple) (t k ξ η : ℂ) :
    kernel p t k ξ η = ∑ r : Fin p.n, coefficients p t k ξ r *
      (Polynomial.Chebyshev.T ℂ ((r : ℤ) - p.g)).eval η := by
  classical
  simp only [kernel, coefficients, Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_mul]

theorem exists_nonzero_row_of_det_eq_zero {p : Tuple} {t k : ℂ}
    (hD : D p t k = 0) : ∃ x : Fin p.n → ℂ, x ≠ 0 ∧ x ᵥ* A p t k = 0 :=
  Matrix.exists_vecMul_eq_zero_iff.mpr hD

theorem exists_unique_row_with_pairing {p : Tuple} {t k : ℂ} (hD : D p t k ≠ 0)
    (v : Fin p.n → ℂ) : ∃! x : Fin p.n → ℂ, x ᵥ* A p t k = v := by
  refine ⟨v ᵥ* (A p t k)⁻¹, ?_, ?_⟩
  · change (v ᵥ* (A p t k)⁻¹) ᵥ* A p t k = v
    rw [Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD), Matrix.vecMul_one]
  · intro y hy
    apply row_eq_of_pairing_eq hD
    rw [hy, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD), Matrix.vecMul_one]

/-- If a row annihilates the perturbed matrix, its original moments are the negative
displacement moments. -/
theorem row_pairing_of_perturbed_zero {P : CatalanMeasure.Parametric.Parameters}
    {j : ℕ} {t k d : ℂ} {x : Fin (nominal P j).n → ℂ}
    (hx : x ᵥ* (A (nominal P j) t k + d • L P j) = 0) :
    x ᵥ* A (nominal P j) t k = -d • (x ᵥ* L P j) := by
  rw [Matrix.vecMul_add, Matrix.vecMul_smul] at hx
  simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hx

/-- The last implication in the disc argument does not require the Chebyshev
polynomials of opposite indices to be independent. -/
theorem det_perturbed_ne_zero_of_row {P : CatalanMeasure.Parametric.Parameters}
    {j : ℕ} {t k d : ℂ} (hD : D (nominal P j) t k ≠ 0)
    (h : ∀ x : Fin (nominal P j).n → ℂ,
      x ᵥ* (A (nominal P j) t k + d • L P j) = 0 → x ᵥ* L P j = 0) :
    E P j t k d ≠ 0 := by
  intro hz
  obtain ⟨x, hx, hpair⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  apply hx
  apply row_eq_zero_of_pairing_eq_zero hD
  have hp := row_pairing_of_perturbed_zero hpair
  simpa [h x hpair] using hp

#print axioms coefficients_pairing
#print axioms row_eq_of_pairing_eq
#print axioms kernel_eq_sum_coefficients
#print axioms exists_nonzero_row_of_det_eq_zero
#print axioms exists_unique_row_with_pairing
#print axioms det_perturbed_ne_zero_of_row

end CatalanCore.Uniform.Decay.Machine.RH.Beta
