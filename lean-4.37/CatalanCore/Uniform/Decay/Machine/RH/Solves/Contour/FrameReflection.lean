module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OuterReflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.LensReflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FrozenFrame
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def reflectedCoupling (ρ : ℂ → ℂ) (k : ℂ) : ℂ := star (ρ (star k))

theorem frozenFrame_reflection {P : Parameters} (C : Curve P) (ρ : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hz : 0 < z.im) :
    frozenFrame C (reflectedCoupling ρ) j (star t) (star k) o (star z) =
      reflectionGauge C j*entryConjugate (frozenFrame C ρ j t k o z)*reflectionSign := by
  have hc : Beta.z₂ (star z)^(2*(Beta.tuple P j o).g)*reflectedCoupling ρ (star k) =
      star (Beta.z₂ z^(2*(Beta.tuple P j o).g)*ρ k) := by
    simp only [reflectedCoupling,star_star,z₂_star_nonreal hz.ne',star_mul,star_zpow₀]
    ring
  have he (v : ℂ) : (1+single 1 0 (star v) : Mat) =
      reflectionSign*entryConjugate (1+single 1 0 v)*reflectionSign := by
    rw [entryConjugate_add,entryConjugate_one,entryConjugate_single,reflectionSign_elementary]
    simp
  dsimp only [frozenFrame,firstFrame]
  rw [hc,he,outer_reflection C j hz,Matrix.mul_inv_rev,Matrix.mul_inv_rev,reflectionSign_inv,
    entryConjugate_mul,entryConjugate_inv _ (unit_elementary 1 0 (by norm_num) _)]
  have hcancel (A : Mat) : reflectionSign*(reflectionSign*A) = A := by
    rw [← Matrix.mul_assoc,reflectionSign_mul,Matrix.one_mul]
  simp only [Matrix.mul_assoc,hcancel]

theorem normalizedFrame_reflection {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (hD : D.Adapted C δ) (ρ : ℂ → ℂ) (j : ℕ) (t k : ℂ) (o : Offset P)
    {z : ℂ} (hz : 0 < z.im) :
    normalizedFrame P C D (frozenFrame C (reflectedCoupling ρ)) j (star t) (star k) o (star z) =
      reflectionGauge C j*entryConjugate (normalizedFrame P C D (frozenFrame C ρ) j t k o z)*
        (reflectionGauge C j)⁻¹ := by
  dsimp only [normalizedFrame]
  rw [frozenFrame_reflection C ρ j t k o hz,lensMatrix_reflection C δ D hD j t k o hz,
    outer_reflection C j hz,Matrix.mul_inv_rev,Matrix.mul_inv_rev,reflectionSign_inv,
    entryConjugate_mul,entryConjugate_mul,entryConjugate_inv _ (outer_unit C j z)]
  have hcancel (A : Mat) : reflectionSign*(reflectionSign*A) = A := by
    rw [← Matrix.mul_assoc,reflectionSign_mul,Matrix.one_mul]
  simp only [Matrix.mul_assoc,hcancel]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

