module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.GrowthCompact

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

theorem phase_logarithmic_growth (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) (a : ℂ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ w ∈ upper, ‖d.z w-a‖ < r →
      ‖Θ w‖ ≤ C*(1+|Real.log ‖d.z w-a‖|) := by
  let M := 2*(‖a‖+1+|d.ξ|)/d.η+1
  have hη := h.η_pos
  have hM : 0 < M := by dsimp [M]; positivity
  let K : Set ℂ := closedBall 0 M ∩ {w | M⁻¹ ≤ ‖w‖ ∧ 0 ≤ w.im}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) M).inter_right
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_const continuous_im))
  have hzero : ∀ w ∈ K, w ≠ 0 := by
    intro w hw hh
    have hn := hw.2.1
    rw [hh,norm_zero] at hn
    exact not_le_of_gt (inv_pos.mpr hM) hn
  obtain ⟨C,r,hC,hr,hb⟩ := compact_phase_log_bound d hK hzero
    (fun w hw => phase_local_log_bound d h hu hΘ hexp hw.2.2 (hzero w hw)) a
  refine ⟨C,min 1 r,hC,lt_min (by norm_num) hr,?_⟩
  intro w hw hwa
  have hn : ‖d.z w‖ ≤ ‖a‖+1 := by
    have hh := norm_add_le (d.z w-a) a
    rw [sub_add_cancel] at hh
    have hwa1 := hwa.trans_le (min_le_left (1 : ℝ) r)
    linarith
  have hbounds := Trace.cover_coordinate_bound d.ξ d.η (‖a‖+1) h.η_pos (by positivity)
    (upper_ne_zero hw) hn
  have hwK : w ∈ K := by
    refine ⟨?_,?_,le_of_lt hw⟩
    · simpa only [mem_closedBall,dist_zero_right] using hbounds.1
    · have hh : ‖w‖⁻¹ ≤ M := by simpa only [norm_inv] using hbounds.2
      exact (inv_le_comm₀ (norm_pos_iff.mpr (upper_ne_zero hw)) hM).mp hh
  exact hb w hwK hw (hwa.trans_le (min_le_right _ _))

/-- Uniform finite-point phase growth on both upper-cover lifts. -/
theorem phase_half_power_growth (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) (a : ℂ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ w ∈ upper,
      0 < ‖d.z w-a‖ → ‖d.z w-a‖ < r →
      ‖Θ w‖ ≤ C*‖d.z w-a‖^(-1/2 : ℝ) := by
  obtain ⟨C,r,hC,hr,hb⟩ := phase_logarithmic_growth d h hu hΘ hexp a
  obtain ⟨δ,hδ,hδb⟩ := Trace.logarithm_half_power_bound
  refine ⟨2*C,min r δ,by positivity,lt_min hr hδ,?_⟩
  intro w hw hd0 hd
  have h1 := hb w hw (hd.trans_le (min_le_left _ _))
  have h2 := hδb ‖d.z w-a‖ ⟨hd0,hd.trans_le (min_le_right _ _)⟩
  nlinarith [mul_le_mul_of_nonneg_left h2 hC]

#print axioms phase_half_power_growth

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
