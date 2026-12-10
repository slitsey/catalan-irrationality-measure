module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex

/-- Rotation moves the cut of the principal power away from the upper real boundary. -/
noncomputable def upperCpow (s z : ℂ) : ℂ := I ^ s * (-I * z) ^ s

/-- The rotated power agrees with the principal power on the closed upper half plane. -/
theorem upperCpow_eq {z : ℂ} (hz : 0 ≤ z.im) (s : ℂ) : upperCpow s z = z ^ s := by
  have hw : 0 ≤ (-I * z).re := by simpa using hz
  have ha := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hw)
  have hm : I.arg + (-I * z).arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I]
    constructor <;> linarith [Real.pi_pos]
  have he := Complex.mul_cpow hm s
  simpa [upperCpow, ← mul_assoc] using he.symm

/-- The rotated power is analytic near every nonzero real point. -/
theorem analyticAt_upperCpow {x : ℝ} (hx : x ≠ 0) (s : ℂ) :
    AnalyticAt ℂ (upperCpow s) (x : ℂ) := by
  have hsl : -I * (x : ℂ) ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa using hx
  exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cpow analyticAt_const hsl)

end CatalanCore.Uniform.Decay.Machine.RH

