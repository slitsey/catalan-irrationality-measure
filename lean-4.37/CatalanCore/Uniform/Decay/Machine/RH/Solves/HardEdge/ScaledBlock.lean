module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Matching
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Block

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Matrix
open scoped Matrix.Norms.Operator


def scaleDiag (c : ℂ) : Mat2 := !![1, 0; 0, c]

noncomputable def scaledEdge (m w : ℂ) : Mat2 := scaleDiag m⁻¹ * edge (m * w) * scaleDiag m

theorem scaleDiag_unit {c : ℂ} (hc : c ≠ 0) : IsUnit (scaleDiag c) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simpa [scaleDiag, Matrix.det_fin_two] using (isUnit_iff_ne_zero.mpr hc)

theorem scaledEdge_unit {m w : ℂ} (hm : m ≠ 0) (hw : w ≠ 0) : IsUnit (scaledEdge m w) := by
  apply ((scaleDiag_unit (inv_ne_zero hm)).mul ?_).mul (scaleDiag_unit hm)
  rw [Matrix.isUnit_iff_isUnit_det, (hardEdge (mul_ne_zero hm hw)).2.1]
  exact (isUnit_iff_ne_zero).mpr (by norm_num)

/-- Constant size gauges make the band jump independent of the size. -/
theorem scaledEdge_jump {m w : ℂ} (hm : m ≠ 0) (hw : w ≠ 0) :
    scaledEdge m w = scaledEdge m (-w) * !![1, 2 / w; 0, 1] := by
  have hcomm : (!![1, 2 / (m * w); 0, 1] : Mat2) * scaleDiag m =
      scaleDiag m * !![1, 2 / w; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaleDiag, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  unfold scaledEdge
  rw [(hardEdge (mul_ne_zero hm hw)).1, show m * -w = -(m * w) by ring]
  simp only [Matrix.mul_assoc]
  rw [hcomm]

noncomputable def normalizedScaledBlock (opened : Bool) (m w : ℂ) : Mat2 :=
  scaledEdge m w * (if opened then !![1, 0; -(w / 2), 1] else 1) *
    !![Complex.exp (-(2 * (m * w))), 0; 0, Complex.exp (2 * (m * w))]

noncomputable def scaledMatchingConstant (w : ℂ) : Mat2 :=
  scaleDiag w * matchingConstant * scaleDiag w⁻¹

/-- The normalized size-gauged block is conjugate to the elementary normalized block. -/
theorem normalizedScaledBlock_eq {m w : ℂ} (hm : m ≠ 0) (hw : w ≠ 0) (opened : Bool) :
    normalizedScaledBlock opened m w =
      scaleDiag w * normalizedBlock opened (m * w) * scaleDiag w⁻¹ := by
  cases opened <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [normalizedScaledBlock, scaledEdge, scaleDiag, normalizedBlock, edge, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    field_simp <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


