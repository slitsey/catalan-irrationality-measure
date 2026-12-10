module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Density

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology

theorem one_sub_square_ne_zero {z : ℂ} (hp : z ≠ 1) (hm : z ≠ -1) : 1 - z ^ 2 ≠ 0 := by
  intro hh
  have hprod : (1 - z) * (1 + z) = 0 := by linear_combination hh
  rcases mul_eq_zero.mp hprod with h | h
  · exact hp (sub_eq_zero.mp h).symm
  · apply hm
    linear_combination h

/-- The size-independent square-root factor is bounded on every compact set avoiding its endpoints. -/
theorem algebraic_density_bound {K : Set ℂ} (hK : IsCompact K)
    (havoid : ∀ z ∈ K, z ≠ 1 ∧ z ≠ -1) :
    ∃ B > (0 : ℝ), ∀ z ∈ K, ‖(1 - z ^ 2) ^ (-1 / 2 : ℂ)‖ ≤ B := by
  have hc : ContinuousOn (fun z : ℂ => ‖1 - z ^ 2‖ ^ (-1 / 2 : ℝ)) K := by
    intro z hz
    exact (((continuousAt_const.sub (continuousAt_id.pow 2)).norm).rpow_const
      (Or.inl (norm_ne_zero_iff.mpr (one_sub_square_ne_zero (havoid z hz).1 (havoid z hz).2)))).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro z hz
  have hh := hB z hz
  have he : ‖(1 - z ^ 2) ^ (-1 / 2 : ℂ)‖ = ‖1 - z ^ 2‖ ^ (-1 / 2 : ℝ) := by
    convert Complex.norm_cpow_real (1 - z ^ 2) (-1 / 2 : ℝ) using 1 <;> norm_num
  rw [he]
  exact (le_abs_self _).trans (hh.trans (by linarith [le_abs_self B]))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
