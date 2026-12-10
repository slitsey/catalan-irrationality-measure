module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Facts
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperFacts
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open CatalanCore.Uniform.Decay.Class Set
open scoped BigOperators

theorem exists_center_left (D : ClassDRationalDesign) :
    ∃ a > (0 : ℝ), ∀ q : GroupedResidueLabel D, (groupedResidueCenter D q).re ≤ -a := by
  let S : ℝ := 1 + ∑ j, (((D.pole j).offset : ℝ)⁻¹)
  have hp (j : Fin D.poleCount) : (0 : ℝ) < ((D.pole j).offset : ℝ) := by
    exact_mod_cast (D.pole j).offset_pos
  have hsum : 0 ≤ ∑ j, (((D.pole j).offset : ℝ)⁻¹) :=
    Finset.sum_nonneg fun j _ => inv_nonneg.mpr (hp j).le
  have hS : 0 < S := by dsimp [S]; linarith
  refine ⟨1 / S, one_div_pos.mpr hS, fun q => ?_⟩
  have hs : (((D.pole q.1.val).offset : ℝ)⁻¹) ≤ ∑ j, (((D.pole j).offset : ℝ)⁻¹) :=
    Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hp j).le) (Finset.mem_univ q.1.val)
  have hbound : 1 / S ≤ ((D.pole q.1.val).offset : ℝ) := by
    apply (div_le_iff₀ hS).mpr
    have hh := mul_le_mul_of_nonneg_left hs (hp q.1).le
    rw [mul_inv_cancel₀ (hp q.1).ne'] at hh
    dsimp [S]
    nlinarith
  rw [residueCenter_re]
  linarith [Nat.cast_nonneg (α := ℝ) q.2.1]

theorem helper_contour_gap (D : ClassDRationalDesign) {x B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (q : GroupedResidueLabel D) {z : ℂ} (hz : |z.re - x| ≤ B * |z.im|) :
    1 / (B + 1) ≤ ‖helperPoint D (c * x) q - (c : ℂ) * z‖ := by
  have hz' : |((c : ℂ) * z).re - c * x| ≤ B * |((c : ℂ) * z).im| := by
    have hh := mul_le_mul_of_nonneg_left hz hc.le
    have habs : |c * z.re - c * x| = c * |z.re - x| := by
      rw [← mul_sub, abs_mul, abs_of_pos hc]
    simpa [Complex.mul_re, Complex.mul_im, habs, abs_mul, abs_of_pos hc, mul_assoc, mul_left_comm] using hh
  have hh := real_cone_gap hB (helper_crossing_gap D (c * x) q) hz'
  simpa [helperPoint] using hh

end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
