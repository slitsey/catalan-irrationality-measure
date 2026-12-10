module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.PhaseGrowth.CoordinateBounds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set

 theorem abs_log_of_product_control {r d D : ℝ} (hr : 0<r) (hd : 0<d) (hD : 0<D)
    (h1 : d≤D*r) (h2 : d*r≤D) :
    |Real.log r|≤|Real.log D|+|Real.log d| := by
  have ha := Real.log_le_log hd h1
  have hb := Real.log_le_log (mul_pos hd hr) h2
  rw [Real.log_mul hD.ne' hr.ne'] at ha
  rw [Real.log_mul hd.ne' hr.ne'] at hb
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (Real.log D),le_abs_self (Real.log d),neg_abs_le (Real.log d)]

 theorem norm_log_le_abs_log_norm_add_pi (z : ℂ) :
    ‖Complex.log z‖≤|Real.log ‖z‖|+Real.pi := by
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re,Complex.log_im] at h
  linarith [Complex.abs_arg_le_pi z]

#print axioms abs_log_of_product_control
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


