module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ScaledBlock

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Matrix
open scoped Matrix.Norms.Operator

/-- Size gauges leave only the exponential arguments dependent on size. -/
theorem scaledEdge_formula {m w : ℂ} (hm : m ≠ 0) (hw : w ≠ 0) :
    scaledEdge m w =
      !![Complex.cosh (2 * (m * w)), Complex.exp (-(2 * (m * w))) / w;
         w * Complex.sinh (2 * (m * w)), -Complex.exp (-(2 * (m * w)))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaledEdge, scaleDiag, edge, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem scaledEdge_det {m w : ℂ} (hm : m ≠ 0) (hw : w ≠ 0) :
    (scaledEdge m w).det = -1 := by
  simp only [scaledEdge, Matrix.det_mul, (hardEdge (mul_ne_zero hm hw)).2.1]
  simp [scaleDiag, Matrix.det_fin_two, hm] <;> field_simp <;> ring

/-- Only the first inverse row has an inverse-root singularity at the hard edge. -/
theorem scaledEdge_inverse {m w : ℂ} (hm : m ≠ 0) (hw : w ≠ 0) :
    (scaledEdge m w)⁻¹ =
      !![Complex.exp (-(2 * (m * w))), Complex.exp (-(2 * (m * w))) / w;
         w * Complex.sinh (2 * (m * w)), -Complex.cosh (2 * (m * w))] := by
  rw [Matrix.inv_def, scaledEdge_det hm hw, scaledEdge_formula hm hw, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply, Ring.inverse_eq_inv]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
