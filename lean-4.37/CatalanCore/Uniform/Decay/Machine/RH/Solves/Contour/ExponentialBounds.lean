module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries
@[expose] public section
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem decay_mono (j : ℕ) {c d : ℝ} (h : c ≤ d) :
    Real.exp (-d*j) ≤ Real.exp (-c*j) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg j)

theorem two_single_bound (j : ℕ) (r a s b : Fin 4) (u v : ℂ)
    (A B c d : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ‖u‖ ≤ A*Real.exp (-c*j)) (hv : ‖v‖ ≤ B*Real.exp (-d*j)) :
    ‖(single r a u : Mat)+single s b v‖ ≤ 4*(A+B)*Real.exp (-min c d*j) := by
  have hc := decay_mono j (min_le_left c d)
  have hd := decay_mono j (min_le_right c d)
  calc
    _ ≤ ‖(single r a u : Mat)‖+‖(single s b v : Mat)‖ := norm_add_le _ _
    _ ≤ 4*‖u‖+4*‖v‖ := add_le_add (norm_single_le r a u) (norm_single_le s b v)
    _ ≤ 4*(A*Real.exp (-c*j))+4*(B*Real.exp (-d*j)) := by gcongr
    _ ≤ 4*(A*Real.exp (-min c d*j))+4*(B*Real.exp (-min c d*j)) := by gcongr
    _ = _ := by ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
