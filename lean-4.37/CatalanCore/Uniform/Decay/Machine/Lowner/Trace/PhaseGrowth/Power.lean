module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.PhaseGrowth.Near
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set Filter Topology

 theorem phase_half_power_growth (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0<η) (a : ℂ) :
    ∃ C r : ℝ, 0≤C ∧ 0<r ∧ ∀ w ∈ CoverAux.upper,
      0<‖CoverAux.projection ξ η w-a‖ → ‖CoverAux.projection ξ η w-a‖<r →
      ‖phase ξ η charges w‖≤C*‖CoverAux.projection ξ η w-a‖^(-1/2:ℝ) := by
  obtain ⟨C,hC,he⟩ := phase_logarithmic_growth ξ η charges hη a
  obtain ⟨ε,hε,hεsub⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨δ,hδ,hδsub⟩ := logarithm_half_power_bound
  refine ⟨2*C,min ε δ,by positivity,lt_min hε hδ,?_⟩
  intro w hw hd0 hd
  have hp := hεsub (by rw [Complex.dist_eq]; exact lt_of_lt_of_le hd (min_le_left ε δ)) w hw rfl
  have hq := hδsub ‖CoverAux.projection ξ η w-a‖
    ⟨hd0,lt_of_lt_of_le hd (min_le_right ε δ)⟩
  have hm := mul_le_mul_of_nonneg_left hq hC
  nlinarith

#print axioms phase_half_power_growth
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

