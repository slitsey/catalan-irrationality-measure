module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Filter

/-- Inversion on the real line, with the null point removed in the Jacobian theorem. -/
theorem inv_change_variables (g : ℝ → ℝ) :
    ((∫ x : ℝ, g x) = ∫ x : ℝ, g x⁻¹ / x ^ 2) ∧
      (Integrable g ↔ Integrable (fun x : ℝ => g x⁻¹ / x ^ 2)) := by
  let S : Set ℝ := ({0} : Set ℝ)ᶜ
  have hs : MeasurableSet S := (measurableSet_singleton (0 : ℝ)).compl
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  have hae : S =ᵐ[volume] (univ : Set ℝ) := by
    filter_upwards [hne] with x hx
    simp [S, hx]
  have hfull (v : ℝ → ℝ) : (∫ x in S, v x) = ∫ x, v x := by
    rw [setIntegral_congr_set hae, Measure.restrict_univ]
  have hon (v : ℝ → ℝ) : IntegrableOn v S ↔ Integrable v := by
    change Integrable v (volume.restrict S) ↔ Integrable v
    rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
  have himage : Inv.inv '' S = S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact inv_ne_zero (by simpa [S] using hx)
    · intro hy
      refine ⟨y⁻¹, ?_, inv_inv y⟩
      exact inv_ne_zero (by simpa [S] using hy)
  have hd : ∀ x ∈ S, HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(x ^ 2)⁻¹) S x := by
    intro x hx
    exact (hasDerivAt_inv (by simpa [S] using hx)).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x⁻¹) S := inv_injective.injOn
  have heq : (fun x : ℝ => |-(x ^ 2)⁻¹| • g x⁻¹) = (fun x : ℝ => g x⁻¹ / x ^ 2) := by
    funext x
    simp only [abs_neg, abs_inv, abs_pow, sq_abs, smul_eq_mul, div_eq_mul_inv, mul_comm]
  constructor
  · have hh := integral_image_eq_integral_abs_deriv_smul hs hd hinj g
    simpa only [himage, hfull, heq] using hh
  · have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hinj g
    simpa only [himage, hon, heq] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Beta

