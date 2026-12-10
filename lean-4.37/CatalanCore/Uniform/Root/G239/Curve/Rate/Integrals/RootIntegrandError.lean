module
public import Mathlib
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

theorem root_integrand_difference_bound (yw u v U V dt : ℂ) (x ε L : ℝ)
    (hε : 0≤ε) (hL : 0≤L) (hu : ‖u-U‖≤ε) (hv : ‖v-V‖≤ε) (hdt : ‖dt‖≤L) :
    ‖dt*(yw+(x : ℂ)*u-v)-(yw+(x : ℂ)*U-V)*dt‖≤(|x|+1)*ε*L := by
  have he : dt*(yw+(x : ℂ)*u-v)-(yw+(x : ℂ)*U-V)*dt=
      ((x : ℂ)*(u-U)-(v-V))*dt := by ring
  have hn : ‖(x : ℂ)*(u-U)-(v-V)‖≤(|x|+1)*ε := by
    calc
      _ ≤ ‖(x : ℂ)*(u-U)‖+‖v-V‖ := norm_sub_le _ _
      _ = |x| *‖u-U‖+‖v-V‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ |x| *ε+ε := add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg x)) hv
      _ = _ := by ring
  rw [he,norm_mul]
  exact mul_le_mul hn hdt (norm_nonneg _) (by positivity)

#print axioms root_integrand_difference_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
