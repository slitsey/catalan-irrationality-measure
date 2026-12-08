module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexDefs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

 theorem complexSecondTerm_I_re (ξ η x : ℝ) (hη : 0 < η) :
    (complexSecondTerm ξ η x Complex.I).re =
      ((ξ-x)^2-η^2)/2*Real.log (w ξ η x)-η*(ξ-x)*Real.pi/2 := by
  simp [complexSecondTerm,Trace.log_ratio_I ξ η x hη,Complex.log_I,
    div_eq_mul_inv,pow_two,Complex.mul_re,Complex.mul_im]
  <;> ring

private theorem complexTip_sum_re (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    ((charges.map fun q => (q.2 : ℂ)*complexSecondTerm ξ η q.1 Complex.I).sum).re =
      (ξ^2-η^2)/2*logarithmicMoment ξ η charges-ξ*L ξ η charges+
      logarithmicSecondMoment ξ η charges/2-
      η*Real.pi/2*(ξ*(charges.map Prod.snd).sum-Trace.firstMoment charges) := by
  induction charges with
  | nil => simp [logarithmicMoment,L,logarithmicSecondMoment,Trace.firstMoment]
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      complexSecondTerm_I_re _ _ _ hη,logarithmicMoment,L,
      logarithmicSecondMoment,Trace.firstMoment] at ih ⊢
    rw [ih]
    ring

 theorem complexUnmarked_I_re (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (hm : Trace.Moments ξ η charges) :
    (complexUnmarked ξ η charges Complex.I).re = logarithmicSecondMoment ξ η charges/2 := by
  unfold complexUnmarked
  rw [Complex.add_re,Complex.add_re,complexTip_sum_re ξ η charges hη,
    hm.logarithmic,hm.weight]
  simp [Trace.constant,div_eq_mul_inv,pow_two,Complex.mul_re,Complex.mul_im]
  <;> ring

 theorem complexSecondTerm_real_re (ξ η x t : ℝ) (hη : 0 < η) :
    (complexSecondTerm ξ η x (w ξ η t : ℂ)).re = secondTerm ξ η x t := by
  unfold complexSecondTerm
  rw [Trace.projection_real_coordinate ξ η t hη,tipRoot_real_coordinate ξ η t hη]
  simp [div_eq_mul_inv,pow_two,Complex.mul_re,Complex.mul_im,
    Trace.log_ratio_real_re,Complex.log_ofReal_re,secondTerm,boundaryTerm,term,
    algebraicPrimitive,Real.log_abs]
  <;> ring

private theorem complexReal_sum_re (ξ η t : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    ((charges.map fun q => (q.2 : ℂ)*complexSecondTerm ξ η q.1 (w ξ η t : ℂ)).sum).re =
      (charges.map fun q => q.2*secondTerm ξ η q.1 t).sum := by
  induction charges with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,ih,
      complexSecondTerm_real_re _ _ _ _ hη]

 theorem complexV_real_re (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) (hη : 0 < η)
    (hm : Trace.Moments ξ η charges) :
    (complexV ξ η charges (w ξ η t : ℂ)).re = V ξ η charges t := by
  unfold complexV
  rw [Complex.sub_re,complexUnmarked_I_re ξ η charges hη hm]
  unfold complexUnmarked
  rw [Complex.add_re,Complex.add_re,complexReal_sum_re ξ η t charges hη,
    Trace.projection_real_coordinate ξ η t hη]
  simp [Trace.constant,div_eq_mul_inv,pow_two,Complex.mul_re,Complex.mul_im,V,secondPrimitive]
  <;> ring

#print axioms complexV_I
#print axioms complexV_real_re
end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive
