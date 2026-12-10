module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RealBranchChange

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

noncomputable def invertedMass (F : ℝ → ℂ) (x : ℝ) : ℂ := (x ^ 2)⁻¹ • F x⁻¹

theorem image_inv_nonzero : (fun x : ℝ => x⁻¹) '' ({0}ᶜ : Set ℝ) = {0}ᶜ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [mem_compl_iff, mem_singleton_iff] at hy ⊢
    exact inv_ne_zero hy
  · intro hx
    simp only [mem_compl_iff, mem_singleton_iff] at hx
    exact ⟨x⁻¹, by simpa using inv_ne_zero hx, inv_inv x⟩

theorem abs_inv_derivative (x : ℝ) : |-(1 : ℝ) / x ^ 2| = (x ^ 2)⁻¹ := by
  rw [abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg x), one_div]

theorem integral_real_inversion (F : ℝ → ℂ) : (∫ x : ℝ, F x) = ∫ x : ℝ, invertedMass F x := by
  have hh := integral_image_eq_integral_abs_deriv_smul (measurableSet_singleton (0 : ℝ)).compl
    (fun (x : ℝ) (hx : x ∈ ({0}ᶜ : Set ℝ)) =>
      ((hasDerivAt_id x).inv (by simpa using hx)).hasDerivWithinAt)
    (inv_injective.injOn : Set.InjOn (fun x : ℝ => x⁻¹) ({0}ᶜ : Set ℝ)) F
  change (∫ x in (fun y : ℝ => y⁻¹) '' ({0}ᶜ : Set ℝ), F x) =
    ∫ x in ({0}ᶜ : Set ℝ), |-(1 : ℝ) / x ^ 2| • F x⁻¹ at hh
  rw [image_inv_nonzero] at hh
  simpa only [restrict_compl_singleton, abs_inv_derivative, invertedMass] using hh

theorem integrable_real_inversion_iff (F : ℝ → ℂ) :
    Integrable F ↔ Integrable (invertedMass F) := by
  change Integrable F ↔ Integrable (fun x : ℝ => (x ^ 2)⁻¹ • F x⁻¹)
  have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul (measurableSet_singleton (0 : ℝ)).compl
    (fun (x : ℝ) (hx : x ∈ ({0}ᶜ : Set ℝ)) =>
      ((hasDerivAt_id x).inv (by simpa using hx)).hasDerivWithinAt)
    (inv_injective.injOn : Set.InjOn (fun x : ℝ => x⁻¹) ({0}ᶜ : Set ℝ)) F
  change IntegrableOn F ((fun y : ℝ => y⁻¹) '' ({0}ᶜ : Set ℝ)) ↔
    IntegrableOn (fun x : ℝ => |-(1 : ℝ) / x ^ 2| • F x⁻¹) ({0}ᶜ : Set ℝ) at hh
  rw [image_inv_nonzero] at hh
  simpa only [IntegrableOn, restrict_compl_singleton, abs_inv_derivative, invertedMass] using hh

#print axioms integral_real_inversion
#print axioms integrable_real_inversion_iff

end CatalanCore.Uniform.Decay.Machine.RH.Beta
