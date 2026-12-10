module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootContinuity

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology

/-- The norm of the physical square root has a continuous coefficient at the hard edge. -/
theorem norm_sq_factor (z : ℂ) :
    ‖Beta.sq z‖ = ‖z - 1‖ ^ (1 / 2 : ℝ) * ‖z + 1‖ ^ (1 / 2 : ℝ) := by
  simp only [Beta.sq, norm_mul]
  rw [show ‖(z - 1) ^ (1 / 2 : ℂ)‖ = ‖z - 1‖ ^ (1 / 2 : ℝ) by
      simpa using Complex.norm_cpow_real (z - 1) (1 / 2 : ℝ),
    show ‖(z + 1) ^ (1 / 2 : ℂ)‖ = ‖z + 1‖ ^ (1 / 2 : ℝ) by
      simpa using Complex.norm_cpow_real (z + 1) (1 / 2 : ℝ)]

theorem sqrt_factor_continuous : Continuous (fun z : ℂ => ‖z - 1‖ ^ (1 / 2 : ℝ)) := by
  fun_prop (disch := norm_num)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
