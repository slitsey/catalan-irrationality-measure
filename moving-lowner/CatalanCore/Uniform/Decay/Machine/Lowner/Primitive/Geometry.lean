module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Defs

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

 theorem R_positive (ξ η t : ℝ) (hη : 0 < η) : 0 < R ξ η t := by
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg (t-ξ)]

 theorem R_square (ξ η t : ℝ) : (R ξ η t)^2 = (t-ξ)^2+η^2 := by
  exact Real.sq_sqrt (by positivity)

 theorem abs_sub_lt_R (ξ η t : ℝ) (hη : 0 < η) : |t-ξ| < R ξ η t := by
  have hs := R_square ξ η t
  have hp := R_positive ξ η t hη
  nlinarith [sq_abs (t-ξ), abs_nonneg (t-ξ)]

 theorem R_plus_sub_positive (ξ η t : ℝ) (hη : 0 < η) : 0 < t-ξ+R ξ η t := by
  have h := abs_sub_lt_R ξ η t hη
  have h' := neg_abs_le (t-ξ)
  linarith

 theorem w_positive (ξ η t : ℝ) (hη : 0 < η) : 0 < w ξ η t :=
  div_pos (R_plus_sub_positive ξ η t hη) hη

 theorem R_continuous (ξ η : ℝ) : Continuous (R ξ η) := by
  unfold R
  fun_prop

 theorem w_continuous (ξ η : ℝ) : Continuous (w ξ η) := by
  unfold w
  exact (continuous_id.sub continuous_const |>.add (R_continuous ξ η)).div_const η

 theorem R_hasDerivAt (ξ η t : ℝ) (hη : 0 < η) :
    HasDerivAt (R ξ η) ((t-ξ)/R ξ η t) t := by
  have hp : (t-ξ)^2+η^2 ≠ 0 := by nlinarith [sq_nonneg (t-ξ)]
  have hinner : HasDerivAt (fun s : ℝ => (s-ξ)^2+η^2) (2*(t-ξ)) t := by
    have hs : HasDerivAt (fun s : ℝ => s-ξ) 1 t := (hasDerivAt_id t).sub_const ξ
    convert (hs.mul hs).add_const (η^2) using 1
    · funext s
      simp only [Pi.mul_apply]
      ring
    · ring
  have hd := (Real.hasDerivAt_sqrt hp).comp t hinner
  convert hd using 1
  · rfl
  · dsimp [R]
    field_simp [ne_of_gt (R_positive ξ η t hη)]
    <;> ring

 theorem w_hasDerivAt (ξ η t : ℝ) (hη : 0 < η) :
    HasDerivAt (w ξ η) (w ξ η t/R ξ η t) t := by
  have hd := (((hasDerivAt_id t).sub_const ξ).add (R_hasDerivAt ξ η t hη)).div_const η
  convert hd using 1
  · rfl
  · dsimp [w]
    field_simp [ne_of_gt hη, ne_of_gt (R_positive ξ η t hη)]
    <;> ring

 theorem w_inv (ξ η t : ℝ) (hη : 0 < η) :
    (w ξ η t)⁻¹ = (R ξ η t-(t-ξ))/η := by
  have hs := R_square ξ η t
  have hn := R_plus_sub_positive ξ η t hη
  unfold w
  field_simp [ne_of_gt hη, ne_of_gt hn]
  nlinarith

 theorem w_sub_inv (ξ η t : ℝ) (hη : 0 < η) :
    w ξ η t-(w ξ η t)⁻¹ = 2*(t-ξ)/η := by
  rw [w_inv ξ η t hη]
  unfold w
  ring

 theorem w_add_inv (ξ η t : ℝ) (hη : 0 < η) :
    w ξ η t+(w ξ η t)⁻¹ = 2*R ξ η t/η := by
  rw [w_inv ξ η t hη]
  unfold w
  ring

 theorem w_injective (ξ η : ℝ) (hη : 0 < η) : Function.Injective (w ξ η) := by
  intro a b hab
  have ha := w_sub_inv ξ η a hη
  have hb := w_sub_inv ξ η b hη
  rw [hab] at ha
  have he : 2*(a-ξ)/η = 2*(b-ξ)/η := ha.symm.trans hb
  field_simp [ne_of_gt hη] at he
  linarith

 theorem R_reflect (ξ η t : ℝ) : R ξ η (2*ξ-t) = R ξ η t := by
  unfold R
  congr 1
  ring

 theorem w_reflect (ξ η t : ℝ) (hη : 0 < η) :
    w ξ η (2*ξ-t) = (w ξ η t)⁻¹ := by
  rw [w_inv ξ η t hη]
  unfold w
  rw [R_reflect]
  ring

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


