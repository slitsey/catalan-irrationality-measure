module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ChargeFactor
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set

/-- A bounded physical coordinate keeps both cover sheets in a fixed annulus. -/
 theorem cover_coordinate_bound (ξ η B : ℝ) (hη : 0<η) (hB : 0≤B)
    {w : ℂ} (hw : w ≠ 0) (hz : ‖CoverAux.projection ξ η w‖≤B) :
    ‖w‖ ≤ 2*(B+|ξ|)/η+1 ∧ ‖w⁻¹‖ ≤ 2*(B+|ξ|)/η+1 := by
  let D := 2*(B+|ξ|)/η
  have hD : 0≤D := by dsimp [D]; positivity
  have he : w-w⁻¹=((2/η:ℝ):ℂ)*(CoverAux.projection ξ η w-(ξ:ℂ)) := by
    unfold CoverAux.projection
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hη.ne']
    <;> ring
  have hn : ‖w-w⁻¹‖≤D := by
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (div_pos (by norm_num) hη)]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0≤(2/η:ℝ))).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    dsimp [D]
    have hh : ‖CoverAux.projection ξ η w‖+|ξ|≤B+|ξ| := by linarith
    calc
      _ ≤ (2/η)*(B+|ξ|) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  have h1 := norm_sub_norm_le w w⁻¹
  have h2 := norm_sub_norm_le w⁻¹ w
  rw [norm_sub_rev] at h2
  by_cases h : ‖w‖≤1
  · constructor
    · linarith
    · linarith
  · have hi : ‖w⁻¹‖≤1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge h))
    constructor <;> linarith

#print axioms cover_coordinate_bound
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace



