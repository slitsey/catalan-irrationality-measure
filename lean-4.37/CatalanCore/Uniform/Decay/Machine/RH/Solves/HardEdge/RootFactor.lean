module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootGerms

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology

noncomputable def rootCoefficient (z : ℂ) : ℂ :=
  Complex.I * (1 - z) ^ (1 / 2 : ℂ)

theorem rootCoefficient_analyticAt : AnalyticAt ℂ rootCoefficient (-1) := by
  have hs : 1 - (-1 : ℂ) ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
  have hh := Beta.analyticAt_sqrt_comp (analyticAt_const.sub analyticAt_id) hs
  have hr : AnalyticAt ℂ (fun z : ℂ => (1 - z) ^ (1 / 2 : ℂ)) (-1) := by
    simpa only [Complex.sqrt, ← one_div, Pi.sub_def, id_eq] using hh
  exact analyticAt_const.fun_mul hr

theorem rootCoefficient_ne : rootCoefficient (-1) ≠ 0 := by
  apply mul_ne_zero Complex.I_ne_zero
  apply Complex.cpow_ne_zero_iff.mpr
  left
  norm_num

theorem rootCoefficient_upper {z : ℂ} (hz : 0 < z.im) :
    (z - 1) ^ (1 / 2 : ℂ) = rootCoefficient z := by
  have hh := Beta.sqrt_neg_of_im_pos (z := z - 1) (by simpa using hz)
  simp only [Complex.sqrt, ← one_div] at hh
  rw [show -(z - 1) = 1 - z by ring] at hh
  dsimp [rootCoefficient]
  rw [hh]
  ring_nf
  norm_num [Complex.I_sq]

theorem rootCoefficient_lower {z : ℂ} (hz : z.im < 0) :
    (z - 1) ^ (1 / 2 : ℂ) = -rootCoefficient z := by
  have hh := Beta.sqrt_neg_of_im_neg (z := z - 1) (by simpa using hz)
  simp only [Complex.sqrt, ← one_div] at hh
  rw [show -(z - 1) = 1 - z by ring] at hh
  dsimp [rootCoefficient]
  rw [hh]
  ring_nf
  norm_num [Complex.I_sq]

/-- Dividing by the analytic first factor gives the same principal root on both faces. -/
theorem phaseRoot_factor (H : ℂ → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    phaseRoot H z * rootCoefficient z =
      if 0 < z.im then Beta.sq z * H z / 4 else -(Beta.sq z * H z / 4) := by
  rcases lt_or_gt_of_ne hz with him | him
  · rw [if_neg (not_lt.mpr him.le)]
    rw [Beta.sq, rootCoefficient_lower him]
    dsimp [phaseRoot]
    ring
  · rw [if_pos him]
    rw [Beta.sq, rootCoefficient_upper him]
    dsimp [phaseRoot]
    ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
