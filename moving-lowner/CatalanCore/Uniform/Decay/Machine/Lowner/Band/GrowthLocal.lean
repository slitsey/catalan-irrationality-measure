module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.GrowthLog

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem bounded_phase_coordinate_log (d : Data) {Θ : ℂ → ℂ} {w₀ v : ℂ}
    (ht : Tendsto Θ (𝓝[upper] w₀) (𝓝 v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝[upper] w₀,
      ‖Θ w‖ ≤ C*(1+|Real.log ‖d.z w-d.z w₀‖|) := by
  let C := ‖v‖+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he := ht.norm.eventually (Iio_mem_nhds (by dsimp [C]; linarith : ‖v‖ < C))
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with w hw
  have hh := mul_nonneg hC (abs_nonneg (Real.log ‖d.z w-d.z w₀‖))
  nlinarith

theorem phase_local_log_bound (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {w₀ : ℂ} (hi : 0 ≤ w₀.im) (hw : w₀ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝[upper] w₀,
      ‖Θ w‖ ≤ C*(1+|Real.log ‖d.z w-d.z w₀‖|) := by
  by_cases hup : 0 < w₀.im
  · exact bounded_phase_coordinate_log d
      ((hΘ.differentiableAt (upper_open.mem_nhds hup)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have him : w₀.im = 0 := le_antisymm (le_of_not_gt hup) hi
  have hew : w₀ = (w₀.re : ℂ) := by apply Complex.ext <;> simp [him]
  have hj : w₀.re ≠ 0 := by intro hh; apply hw; rw [hew,hh,Complex.ofReal_zero]
  rw [hew]
  by_cases hr : d.realProjection w₀.re ∈ d.roots
  · obtain ⟨θ,hθ,heθ,_⟩ := continuous_phase_extension d h hΘ.continuousOn hexp hj
      (hu _ hr).1 (hu _ hr).2.1 (hu _ hr).2.2
    exact bounded_phase_coordinate_log d
      ((hθ.tendsto.mono_left nhdsWithin_le_nhds).congr' heθ)
  · obtain ⟨_,K,hK,hKe⟩ := charged_phase_logarithmic_order d h hΘ hexp hj
      (fun r hrr heq => hr (heq ▸ hrr))
    exact logarithmic_phase_coordinate_bound d h.η_pos hj hK hKe

#print axioms phase_local_log_bound

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
