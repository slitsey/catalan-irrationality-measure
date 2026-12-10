module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.GrowthPower
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.PhaseGrowth.EndGrowth

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

/-- Any physical branch of the general Cover phase and its reflection have
the finite end growth required by a LegSystem. -/
theorem endGrowth_of_phase_branches {ι : Type} [Fintype ι] (S : LegSystem ι)
    (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {G : ℂ → ℂ} (hG : ContinuousOn G S.suppᶜ) {c : ℝ} (hc : 0 ≤ c)
    (hbranch : ∀ z, z ∉ S.supp → z.im ≠ 0 →
      ∃ w ∈ upper, (d.z w = z ∨ d.z w = star z) ∧ ‖G z‖ ≤ c+‖Θ w‖)
    (a : ℂ) : EndGrowth S G a := by
  obtain ⟨C1,r1,hC1,hr1,h1⟩ := phase_half_power_growth d h hu hΘ hexp a
  obtain ⟨C2,r2,hC2,hr2,h2⟩ := phase_half_power_growth d h hu hΘ hexp (star a)
  let C := max C1 C2
  let r := min 1 (min r1 r2)
  have hC : 0 ≤ C := le_trans hC1 (le_max_left _ _)
  have hr : 0 < r := lt_min (by norm_num) (lt_min hr1 hr2)
  apply Trace.endGrowth_of_nonreal_bound S hG a (C := c+C) (r := r) (add_nonneg hc hC) hr
  intro z hz hzi hd0 hdr
  obtain ⟨w,hw,he,hGb⟩ := hbranch z hz hzi
  have hph : ‖Θ w‖ ≤ C*‖z-a‖^(-1/2 : ℝ) := by
    rcases he with he | he
    · have hh := h1 w hw (by rw [he]; exact hd0)
        (by rw [he]; exact lt_of_lt_of_le hdr (le_trans (min_le_right _ _) (min_le_left _ _)))
      rw [he] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd0.le _))
    · have hn : ‖d.z w-star a‖ = ‖z-a‖ := by rw [he,← star_sub,norm_star]
      have hh := h2 w hw (by rw [hn]; exact hd0)
        (by rw [hn]; exact lt_of_lt_of_le hdr (le_trans (min_le_right _ _) (min_le_right _ _)))
      rw [hn] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd0.le _))
  have hp : 1 ≤ ‖z-a‖^(-1/2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0
      (le_trans hdr.le (min_le_left _ _)) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hp hc]

#print axioms endGrowth_of_phase_branches

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
