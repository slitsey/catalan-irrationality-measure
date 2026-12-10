module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Facts
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open CatalanCore.Uniform.Decay.Class

noncomputable abbrev helperDenom (D : ClassDRationalDesign) : ℕ := 2 * (Fintype.card (KeptHelper D) + 1)

noncomputable def helperNumerator (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) : ℤ :=
  helperInteger D x q * helperDenom D + (Fintype.card (KeptHelper D) + 1 : ℕ) +
    (Fintype.equivFin (KeptHelper D) (groupedResidueHelper D q)).val

theorem helperCoordinate_num (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) :
    helperCoordinate D x q = (helperNumerator D x q : ℚ) / helperDenom D := by
  unfold helperCoordinate helperNumerator keptOffset helperDenom
  push_cast
  have hD : (2 : ℚ) * ((Fintype.card (KeptHelper D) : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem helper_radius_gap (D : ClassDRationalDesign) (x : ℝ) {q w : GroupedResidueLabel D} (hqw : q ≠ w) :
    1 / (helperDenom D : ℝ) ≤ ‖helperPoint D x q - helperPoint D x w‖ := by
  have hn : helperNumerator D x q ≠ helperNumerator D x w := by
    intro he
    apply hqw
    apply helperCoordinate_injective D x
    rw [helperCoordinate_num, helperCoordinate_num, he]
  have hi : (1 : ℤ) ≤ |helperNumerator D x q - helperNumerator D x w| := by
    have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
    omega
  have hD : (0 : ℚ) < helperDenom D := by dsimp [helperDenom]; positivity
  have hq : 1 / (helperDenom D : ℚ) ≤ |helperCoordinate D x q - helperCoordinate D x w| := by
    rw [helperCoordinate_num, helperCoordinate_num, ← sub_div, abs_div, abs_of_pos hD]
    apply div_le_div_of_nonneg_right _ hD.le
    exact_mod_cast hi
  have hR : (1 : ℝ) / helperDenom D ≤ |(helperCoordinate D x q : ℝ) - (helperCoordinate D x w : ℝ)| := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hh
    simpa [helperDenom] using hh
  have he : helperPoint D x q - helperPoint D x w =
      (((helperCoordinate D x q : ℝ) - (helperCoordinate D x w : ℝ) : ℝ) : ℂ) := by
    unfold helperPoint
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact hR

end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped

