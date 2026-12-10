module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FrameReflection
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem frozen_normalized_unit {P : Parameters} (C : Curve P) (D : Lenses)
    (ρ : ℂ → ℂ) (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) :
    IsUnit (normalizedFrame P C D (frozenFrame C ρ) j t k o z) :=
  ((frozenFrame_unit C ρ j t k o z).mul (lensMatrix_unit P D j t k o z)).mul
    (Matrix.isUnit_nonsing_inv_iff.mpr (outer_unit C j z))

theorem normalizedFrame_inverse_reflection {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (hD : D.Adapted C δ) (ρ : ℂ → ℂ) (j : ℕ) (t k : ℂ) (o : Offset P)
    {z : ℂ} (hz : 0 < z.im) :
    (normalizedFrame P C D (frozenFrame C (reflectedCoupling ρ)) j (star t) (star k) o (star z))⁻¹ =
      reflectionGauge C j*entryConjugate ((normalizedFrame P C D (frozenFrame C ρ) j t k o z)⁻¹)*
        (reflectionGauge C j)⁻¹ := by
  rw [normalizedFrame_reflection C δ D hD ρ j t k o hz,
    inverse_conjugation _ _ (reflectionGauge_unit C j)
      (entryConjugate_isUnit _ (frozen_normalized_unit C D ρ j t k o z)),
    entryConjugate_inv _ (frozen_normalized_unit C D ρ j t k o z)]

theorem nonreal_not_marked {P : Parameters} (C : Curve P) {z : ℂ} (hz : z.im ≠ 0) : z ∉ marked C := by
  intro hm
  simp only [marked,Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  rcases hm with h|h|h|h|h|h|h|h|h <;> subst z <;> simp at hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
