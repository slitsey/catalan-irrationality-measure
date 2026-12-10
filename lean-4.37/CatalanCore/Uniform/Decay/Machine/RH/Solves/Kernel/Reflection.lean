module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Rates

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Complex

theorem half_power_star {w : ℂ} (hw : w.im ≠ 0) :
    ((starRingEnd ℂ) w) ^ (1 / 2 : ℂ) = (starRingEnd ℂ) (w ^ (1 / 2 : ℂ)) := by
  have ha : w.arg ≠ Real.pi := by
    intro h
    exact hw (Complex.arg_eq_pi_iff.mp h).2
  have he : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    apply Complex.ext <;> norm_num
  simpa only [he] using Complex.conj_cpow w (1 / 2 : ℂ) ha

theorem sq_star {z : ℂ} (hz : z.im ≠ 0) :
    Beta.sq ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Beta.sq z) := by
  have hm : ((starRingEnd ℂ) z) - 1 = (starRingEnd ℂ) (z - 1) := by simp
  have hp : ((starRingEnd ℂ) z) + 1 = (starRingEnd ℂ) (z + 1) := by simp
  unfold Beta.sq
  rw [hm, hp, half_power_star (by simpa using hz), half_power_star (by simpa using hz), map_mul]

theorem z₂_star {z : ℂ} (hz : z.im ≠ 0) :
    Beta.z₂ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Beta.z₂ z) := by
  simp only [Beta.z₂, sq_star hz, map_add]

/-- Reflection preserves the physical root modulus away from the real axis. -/
theorem reflected_root_norm (z : ℂ) :
    ‖Beta.z₂ (upperProjection z)‖ = ‖Beta.z₂ z‖ := by
  by_cases hu : 0 ≤ z.im
  · rw [upperProjection_eq_self hu]
  · have he : upperProjection z = (starRingEnd ℂ) z := by
      apply Complex.ext <;> simp [upperProjection, abs_of_neg (lt_of_not_ge hu)]
    rw [he, z₂_star (ne_of_lt (lt_of_not_ge hu))]
    exact norm_star _

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof


