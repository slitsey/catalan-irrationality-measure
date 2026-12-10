module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

open Metric Set

/-- Schwarz's estimate removes a vanishing linear factor, including on the diagonal. -/
theorem norm_of_linear_factor_bound (K : ℂ → ℂ) (c z : ℂ) (R M : ℝ) (hR : 0 < R)
    (hK : DifferentiableOn ℂ K (ball c R))
    (hb : ∀ w ∈ ball c R, ‖(w - c) * K w‖ ≤ M) (hz : z ∈ ball c R) :
    ‖K z‖ ≤ M / R := by
  let f : ℂ → ℂ := fun w => (w - c) * K w
  have hf : DifferentiableOn ℂ f (ball c R) :=
    (differentiableOn_id.sub_const c).mul hK
  have hm : MapsTo f (ball c R) (closedBall (f c) M) := by
    intro w hw
    simpa only [Metric.mem_closedBall, f, sub_self, zero_mul, dist_zero_right] using hb w hw
  have hh := Complex.norm_dslope_le_div_of_mapsTo_ball hf hm hz
  have he : dslope f c z = K z := by
    by_cases hzc : z = c
    · subst z
      rw [dslope_same]
      have hd := ((hasDerivAt_id c).sub_const c).mul
        (hK.differentiableAt (ball_mem_nhds c hR)).hasDerivAt
      simpa only [f, Pi.mul_def, id_eq, sub_self, zero_mul, one_mul, add_zero] using hd.deriv
    · simpa only [f, smul_eq_mul] using dslope_sub_smul_of_ne K hzc
  rwa [he] at hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof


