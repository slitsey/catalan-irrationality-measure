module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Differential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Removable
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Real

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex Set Filter Topology

private theorem projection_factor_general (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw0 : w ≠ 0) :
    (CoverAux.projection ξ η w - (x : ℂ)) * w =
      ((η / 2 : ℝ) : ℂ) *
        ((w - (Primitive.w ξ η x : ℂ)) * (w + (Primitive.w ξ η x : ℂ)⁻¹)) := by
  let a := (Primitive.w ξ η x : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Primitive.w_positive ξ η x hη))
  have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hrel : ((η / 2 : ℝ) : ℂ) * (a - a⁻¹) = (x : ℂ) - (ξ : ℂ) := by
    have hh := congrArg (fun r : ℝ => (r : ℂ)) (Primitive.w_sub_inv ξ η x hη)
    push_cast at hh ⊢
    change a - a⁻¹ = 2 * ((x : ℂ) - (ξ : ℂ)) / (η : ℂ) at hh
    rw [hh]
    field_simp [hη0]
    <;> ring
  change (CoverAux.projection ξ η w - (x : ℂ)) * w =
    ((η / 2 : ℝ) : ℂ) * ((w - a) * (w + a⁻¹))
  have he : ((η / 2 : ℝ) : ℂ) * ((w - a) * (w + a⁻¹)) =
      ((η / 2 : ℝ) : ℂ) * (w ^ 2 - 1) - ((x : ℂ) - (ξ : ℂ)) * w := by
    rw [← hrel]
    field_simp [ha]
    <;> ring
  rw [he]
  unfold CoverAux.projection
  field_simp [hw0]
  <;> ring

noncomputable def inverseRatio (ξ η x : ℝ) (w : ℂ) : ℂ :=
  (w + (Primitive.w ξ η x : ℂ)⁻¹) / (w - (Primitive.w ξ η x : ℂ))

theorem inverseRatio_inv (ξ η x : ℝ) (w : ℂ) :
    (inverseRatio ξ η x w)⁻¹ = ratio ξ η x w := by simp [inverseRatio, ratio]

/-- Factor the zero of z-x against the zero of its logarithmic ratio. -/
theorem projection_ratio_factor (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw : w ≠ 0)
    (hd : w + (Primitive.w ξ η x : ℂ)⁻¹ ≠ 0) :
    CoverAux.projection ξ η w - (x : ℂ) =
      (((η / 2 : ℝ) : ℂ) * (w + (Primitive.w ξ η x : ℂ)⁻¹) ^ 2 / w) * ratio ξ η x w := by
  let a := (Primitive.w ξ η x : ℂ)
  calc
    _ = (((η / 2 : ℝ) : ℂ) * ((w - a) * (w + a⁻¹))) / w :=
      (eq_div_iff hw).mpr (projection_factor_general ξ η x hη hw)
    _ = _ := by
      change _ = (((η / 2 : ℝ) : ℂ) * (w + a⁻¹) ^ 2 / w) * ((w - a) / (w + a⁻¹))
      field_simp [hw, hd]
      <;> ring

/-- The inverse-ratio factor cancels the pole at the other charge lift. -/
theorem projection_inverseRatio_factor (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw : w ≠ 0)
    (hn : w - (Primitive.w ξ η x : ℂ) ≠ 0) :
    CoverAux.projection ξ η w - (x : ℂ) =
      (((η / 2 : ℝ) : ℂ) * (w - (Primitive.w ξ η x : ℂ)) ^ 2 / w) * inverseRatio ξ η x w := by
  let a := (Primitive.w ξ η x : ℂ)
  calc
    _ = (((η / 2 : ℝ) : ℂ) * ((w - a) * (w + a⁻¹))) / w :=
      (eq_div_iff hw).mpr (projection_factor_general ξ η x hη hw)
    _ = _ := by
      change _ = (((η / 2 : ℝ) : ℂ) * (w - a) ^ 2 / w) * ((w + a⁻¹) / (w - a))
      field_simp [hw, hn]
      <;> ring

#print axioms projection_ratio_factor
#print axioms projection_inverseRatio_factor

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace
