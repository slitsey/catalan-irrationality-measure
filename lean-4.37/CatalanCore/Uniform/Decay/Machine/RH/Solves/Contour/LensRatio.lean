module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def lensRatio {P : Parameters} (C : Curve P) (D E : Lenses)
    (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  outer C j z*(lensMatrix P D j t k o z)⁻¹*lensMatrix P E j t k o z*(outer C j z)⁻¹

theorem lensRatio_unit {P : Parameters} (C : Curve P) (D E : Lenses)
    (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) : IsUnit (lensRatio C D E j t k o z) :=
  (((outer_unit C j z).mul (Matrix.isUnit_nonsing_inv_iff.mpr (lensMatrix_unit P D j t k o z))).mul
    (lensMatrix_unit P E j t k o z)).mul (Matrix.isUnit_nonsing_inv_iff.mpr (outer_unit C j z))

theorem normalizedFrame_change_lenses {P : Parameters} (C : Curve P) (D E : Lenses)
    (F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat) (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) :
    normalizedFrame P C E F j t k o z = normalizedFrame P C D F j t k o z*lensRatio C D E j t k o z := by
  have hO := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (outer_unit C j z))
  have hL := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (lensMatrix_unit P D j t k o z))
  symm
  unfold normalizedFrame lensRatio
  calc
    _ = F j t k o z*(lensMatrix P D j t k o z*((outer C j z)⁻¹*outer C j z)*(lensMatrix P D j t k o z)⁻¹)*lensMatrix P E j t k o z*(outer C j z)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hO,Matrix.mul_one,hL,Matrix.mul_one]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
