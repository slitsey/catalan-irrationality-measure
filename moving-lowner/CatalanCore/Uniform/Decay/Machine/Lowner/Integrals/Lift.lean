module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexDefs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex CoverAux

noncomputable def upperTip (ξ η : ℝ) : ℂ := (ξ : ℂ)+(η : ℂ)*Complex.I
noncomputable def lowerTip (ξ η : ℝ) : ℂ := (ξ : ℂ)-(η : ℂ)*Complex.I
noncomputable def liftedRadical (ξ η : ℝ) (z : ℂ) : ℂ :=
  Complex.sqrt (z-upperTip ξ η)*Complex.sqrt (z-lowerTip ξ η)
noncomputable def coverLift (ξ η : ℝ) (z : ℂ) : ℂ :=
  (z-(ξ : ℂ)+liftedRadical ξ η z)/(η : ℂ)

 theorem complexSqrt_square (z : ℂ) : Complex.sqrt z^2=z := by simp [Complex.sqrt]

 theorem liftedRadical_sq (ξ η : ℝ) (z : ℂ) :
    liftedRadical ξ η z^2=(z-(ξ : ℂ))^2+(η : ℂ)^2 := by
  rw [liftedRadical,mul_pow,complexSqrt_square,complexSqrt_square]
  unfold upperTip lowerTip
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem lift_inverse_product (ξ η : ℝ) (z : ℂ) (hη : η≠0) :
    coverLift ξ η z*((liftedRadical ξ η z-(z-(ξ : ℂ)))/(η : ℂ))=1 := by
  have he : (η : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hη
  have hs := liftedRadical_sq ξ η z
  unfold coverLift
  field_simp [he]
  linear_combination hs

 theorem coverLift_ne_zero (ξ η : ℝ) (z : ℂ) (hη : η≠0) : coverLift ξ η z≠0 := by
  have hp := lift_inverse_product ξ η z hη
  intro hz
  rw [hz,zero_mul] at hp
  exact zero_ne_one hp

 theorem coverLift_inv (ξ η : ℝ) (z : ℂ) (hη : η≠0) :
    (coverLift ξ η z)⁻¹=(liftedRadical ξ η z-(z-(ξ : ℂ)))/(η : ℂ) :=
  inv_eq_of_mul_eq_one_right (lift_inverse_product ξ η z hη)

 theorem projection_coverLift (ξ η : ℝ) (z : ℂ) (hη : η≠0) :
    CoverAux.projection ξ η (coverLift ξ η z)=z := by
  unfold CoverAux.projection
  rw [coverLift_inv ξ η z hη]
  unfold coverLift
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hη]
  <;> ring

 theorem tipRoot_coverLift (ξ η : ℝ) (z : ℂ) (hη : η≠0) :
    CoverAux.tipRoot η (coverLift ξ η z)=liftedRadical ξ η z := by
  unfold CoverAux.tipRoot
  rw [coverLift_inv ξ η z hη]
  unfold coverLift
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hη]
  <;> ring

 theorem coverLift_mem_upper (ξ η : ℝ) (hη : 0<η) {z : ℂ} (hz : 0<z.im) :
    coverLift ξ η z∈CoverAux.upper := by
  have he := CoverAux.projection_im ξ η (coverLift ξ η z)
  rw [projection_coverLift ξ η z (ne_of_gt hη)] at he
  change 0<(coverLift ξ η z).im
  by_contra hn
  have hle := le_of_not_gt hn
  have hs : (coverLift ξ η z).im+(coverLift ξ η z).im/Complex.normSq (coverLift ξ η z)≤0 :=
    add_nonpos hle (div_nonpos_of_nonpos_of_nonneg hle (Complex.normSq_nonneg _))
  have hm := mul_nonpos_of_nonneg_of_nonpos (half_pos hη).le hs
  linarith

@[simp] theorem coverLift_tip (ξ η : ℝ) (hη : η≠0) : coverLift ξ η (upperTip ξ η)=Complex.I := by
  unfold coverLift liftedRadical
  simp only [sub_self,Complex.sqrt_zero,zero_mul,add_zero]
  unfold upperTip
  field_simp [Complex.ofReal_ne_zero.mpr hη]
  <;> ring

#print axioms projection_coverLift
#print axioms coverLift_mem_upper
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals

