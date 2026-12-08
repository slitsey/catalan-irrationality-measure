module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.PhaseGrowth.LogBound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set

 theorem log_ratio_bound_of_annulus (ξ η x K M : ℝ) (hη : 0<η) (hK : 0<K) (hM : 0<M)
    {w : ℂ} (hw : w ∈ CoverAux.upper)
    (hi : ‖w⁻¹‖≤K)
    (hn : ‖w-(Primitive.w ξ η x:ℂ)‖≤M)
    (hd : ‖w+(Primitive.w ξ η x:ℂ)⁻¹‖≤M) :
    ‖Complex.log (ratio ξ η x w)‖ ≤
      |Real.log ((η/2)*M^2*K)|+|Real.log ‖CoverAux.projection ξ η w-(x:ℂ)‖|+Real.pi := by
  let a : ℂ := (Primitive.w ξ η x:ℂ)
  let d := ‖CoverAux.projection ξ η w-(x:ℂ)‖
  let r := ‖ratio ξ η x w‖
  let D := (η/2)*M^2*K
  have hnum : w-a ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [a,Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hh
    exact (show 0<w.im from hw).ne' hh
  have hden := ratio_den_ne_zero ξ η x hw
  have hw0 := CoverAux.upper_ne_zero hw
  have hp : CoverAux.projection ξ η w-(x:ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [a,Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hh
    exact (CoverAux.projection_mem_upper ξ hη hw).ne' hh
  have hr : 0<r := norm_pos_iff.mpr (div_ne_zero hnum hden)
  have hdist : 0<d := norm_pos_iff.mpr hp
  have hD : 0<D := by dsimp [D]; positivity
  have hfac : d=((η/2)*‖w+a⁻¹‖^2*‖w⁻¹‖)*r := by
    dsimp only [d,r]
    rw [projection_ratio_factor ξ η x hη hw0 hden]
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (half_pos hη),abs_of_pos hη,abs_of_pos (by norm_num : (0:ℝ)<2),norm_inv]
    ring
  have hifac : d*r=(η/2)*‖w-a‖^2*‖w⁻¹‖ := by
    have hh := projection_inverseRatio_factor ξ η x hη hw0 hnum
    have hh' := congrArg norm hh
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (half_pos hη),abs_of_pos hη,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh'
    have hii : ‖inverseRatio ξ η x w‖=r⁻¹ := by
      have he : inverseRatio ξ η x w=(ratio ξ η x w)⁻¹ := by simp [inverseRatio,ratio]
      rw [he,norm_inv]
    rw [hii] at hh'
    dsimp only [d]
    rw [hh']
    rw [mul_assoc,inv_mul_cancel₀ hr.ne',mul_one,norm_inv]
    dsimp only [a]
    ring
  have hb1 : d≤D*r := by
    rw [hfac]
    apply mul_le_mul_of_nonneg_right _ hr.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (half_pos hη).le)
      hi (norm_nonneg _) (by positivity)
  have hb2 : d*r≤D := by
    rw [hifac]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (half_pos hη).le)
      hi (norm_nonneg _) (by positivity)
  have hb := abs_log_of_product_control hr hdist hD hb1 hb2
  have hh := norm_log_le_abs_log_norm_add_pi (ratio ξ η x w)
  dsimp only [r,d,D] at hb
  linarith

#print axioms log_ratio_bound_of_annulus
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


