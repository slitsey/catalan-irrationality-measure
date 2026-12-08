module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Bridge
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set
 theorem log_ratio_derivative_rational (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw : w ∈ CoverAux.upper) :
    (((Primitive.w ξ η x:ℂ)+(Primitive.w ξ η x:ℂ)⁻¹)/
      ((w-(Primitive.w ξ η x:ℂ))*(w+(Primitive.w ξ η x:ℂ)⁻¹))) =
      (Primitive.R ξ η x:ℂ)/(w*(CoverAux.projection ξ η w-(x:ℂ))) := by
  have hz : CoverAux.projection ξ η w-(x:ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    have hp := CoverAux.projection_mem_upper ξ hη hw
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hh
    exact hp.ne' hh
  have h := projection_log_derivative ξ η x hη hw
  apply (eq_div_iff (mul_ne_zero (CoverAux.upper_ne_zero hw) hz)).mpr
  rw [mul_comm w, ← mul_assoc, mul_comm _ (CoverAux.projection ξ η w-(x:ℂ)), h]
  exact div_mul_cancel₀ _ (CoverAux.upper_ne_zero hw)

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

