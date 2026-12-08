module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.EndpointAnchor
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Normal
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology Metric
noncomputable def endCircleDirection (x : ℝ) : ℂ := (1+I*(x:ℂ))/(1-I*(x:ℂ))
 theorem endCircle_den (x : ℝ) : (1:ℂ)-I*(x:ℂ) ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num [Complex.sub_re,Complex.mul_re] at hh
 theorem endCircle_parts (x : ℝ) :
    (endCircleDirection x).re=(1-x^2)/(1+x^2) ∧
    (endCircleDirection x).im=2*x/(1+x^2) := by
  constructor <;> norm_num [endCircleDirection,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> ring
 theorem endCircle_norm (x : ℝ) : ‖endCircleDirection x‖=1 := by
  rw [endCircleDirection,norm_div]
  have he : ‖(1:ℂ)+I*(x:ℂ)‖=‖(1:ℂ)-I*(x:ℂ)‖ := by
    rw [←Complex.norm_conj ((1:ℂ)+I*(x:ℂ))]
    congr 1
    simp [sub_eq_add_neg]
  rw [he,div_self (norm_ne_zero_iff.mpr (endCircle_den x))]
 theorem endCircle_zero : endCircleDirection 0=1 := by norm_num [endCircleDirection]
 theorem endCircle_injective : Function.Injective endCircleDirection := by
  intro x y he
  have hh := (div_eq_div_iff (endCircle_den x) (endCircle_den y)).mp he
  have hi := congrArg Complex.im hh
  norm_num [Complex.mul_im,Complex.mul_re] at hi
  linarith
 theorem endCircle_upper {x : ℝ} (hx : 0<x) : 0<(endCircleDirection x).im := by
  rw [(endCircle_parts x).2]
  exact div_pos (by linarith) (by positivity)
 theorem endCircle_parameter {v : ℂ} (hv : ‖v‖=1) (hi : 0<v.im) :
    0<v.im/(1+v.re) ∧ endCircleDirection (v.im/(1+v.re))=v := by
  have hs : v.re^2+v.im^2=1 := by
    have hh := Complex.sq_norm v
    rw [hv] at hh
    simpa only [Complex.normSq_apply,one_pow,pow_two,one_mul] using hh.symm
  have hr : 0<1+v.re := by
    have hle := Complex.abs_re_le_norm v
    rw [hv] at hle
    have hb := (abs_le.mp hle).1
    nlinarith
  refine ⟨div_pos hi hr,?_⟩
  apply Complex.ext
  · rw [(endCircle_parts _).1]
    field_simp
    nlinarith [sq_nonneg v.im]
  · rw [(endCircle_parts _).2]
    field_simp
    nlinarith [sq_nonneg v.im]
 theorem endCircle_derivative (x : ℝ) :
    HasDerivAt endCircleDirection ((2:ℂ)*I/(1+(x:ℂ)^2)*endCircleDirection x) x := by
  have hd := (((hasDerivAt_id x).ofReal_comp.const_mul I).const_add 1).div
    (((hasDerivAt_id x).ofReal_comp.const_mul I).const_sub 1) (endCircle_den x)
  have h2 : (1:ℂ)+(x:ℂ)^2 ≠ 0 := by
    have he : ((1+x^2:ℝ):ℂ)=(1:ℂ)+(x:ℂ)^2 := by push_cast; rfl
    rw [←he]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  convert hd using 1
  · rfl
  · simp only [endCircleDirection,id_eq,Complex.ofReal_one]
    field_simp [endCircle_den x,h2]
    <;> ring_nf <;> norm_num [pow_succ,I_sq] <;> ring
#print axioms endCircle_parameter
#print axioms endCircle_derivative
end CatalanCore.Uniform.Decay.Machine.LownerSheet



