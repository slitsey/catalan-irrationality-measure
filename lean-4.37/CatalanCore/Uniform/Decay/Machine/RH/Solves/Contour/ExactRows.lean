module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RowNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RightBandCore
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNonzero
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem left_band_jump_eq {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) (j : ℕ) (t k : ℂ) (ht : ‖t‖ = 1)
    (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 1) :
    jump C D j t k o 1 x = model P C j t o 1 x := by
  have ht0 : t ≠ 0 := by intro hh; simp [hh] at ht
  have hz0 : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_lt (lt_trans hx.2 (by norm_num : (-1 : ℝ) < 0))
  have hz1 : (x : ℂ) ≠ 1 := by exact_mod_cast ne_of_lt (lt_trans hx.2 (by norm_num : (-1 : ℝ) < 1))
  have hzm : (x : ℂ) ≠ -1 := by exact_mod_cast ne_of_lt hx.2
  have ha := rawRowWeight_ne_zero (Beta.tuple P j o) ht0 false hz0 hz1 hzm
  calc
    jump C D j t k o 1 x = outerSide C j false x *
      ((lensSide P D j t k o 1 false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x * lensSide P D j t k o 1 true x) *
      (outerSide C j true x)⁻¹ := by simp only [jump,Matrix.mul_assoc]
    _ = rowSwap (offsetRow P o 0 x*leftWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ x) := by
      rw [left_band_core C D hD j t k o hx ha,row_band_normalization C j 1 (Or.inl rfl) hx _ ha,
        physical_row_band_left hP C j t o hx]
    _ = model P C j t o 1 x := (model_row_left P C j t o x).symm

theorem right_band_jump_eq {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) (j : ℕ) (t k : ℂ) (ht : ‖t‖ = 1)
    (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 7) :
    jump C D j t k o 7 x = model P C j t o 7 x := by
  have ht0 : t ≠ 0 := by intro hh; simp [hh] at ht
  have hx1 : 1 < x := lt_trans C.order.2.2.2.2.2.2.1 hx.1
  have hz0 : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (lt_trans zero_lt_one hx1)
  have hz1 : (x : ℂ) ≠ 1 := by exact_mod_cast ne_of_gt hx1
  have hzm : (x : ℂ) ≠ -1 := by exact_mod_cast ne_of_gt (lt_trans (by norm_num : (-1 : ℝ) < 1) hx1)
  have ha := rawRowWeight_ne_zero (Beta.tuple P j o) ht0 true hz0 hz1 hzm
  calc
    jump C D j t k o 7 x = outerSide C j false x *
      ((lensSide P D j t k o 7 false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x * lensSide P D j t k o 7 true x) *
      (outerSide C j true x)⁻¹ := by simp only [jump,Matrix.mul_assoc]
    _ = rowSwap (offsetRow P o 0 x*rightWeight t x) := by
      rw [right_band_core C D hD j t k o hx ha,row_band_normalization C j 7 (Or.inr rfl) hx _ ha,
        physical_row_band_right hP C j t o hx]
    _ = model P C j t o 7 x := (model_row_right P C j t o x).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
