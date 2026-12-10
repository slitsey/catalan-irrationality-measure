module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers.Defs

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers

open Set

theorem cubic_root_exists : ∃ s : ℝ, s ∈ Icc (sLo : ℝ) sHi ∧ cubic s = 0 := by
  have hl : cubic (sLo : ℝ) < 0 := by norm_num [cubic, sLo]
  have hu : 0 < cubic (sHi : ℝ) := by norm_num [cubic, sHi]
  have hc : Continuous cubic := by unfold cubic; fun_prop
  exact intermediate_value_Icc (by norm_num [sLo, sHi]) hc.continuousOn ⟨hl.le, hu.le⟩

/-- The junction remains conditional on the two primitive sign certificates,
as assigned. Its interval is fixed, rational, and strictly to the left of -g. -/
theorem junction_exists (U : ℝ → ℝ)
    (hU : ContinuousOn U (Icc (jLo : ℝ) jHi))
    (hl : U jLo < 0) (hu : 0 < U jHi) :
    ∃ j : ℝ, j ∈ Ioo (jLo : ℝ) jHi ∧ j < -(g : ℝ) ∧ U j = 0 := by
  obtain ⟨j, hj, hz⟩ := intermediate_value_Icc (by norm_num [jLo, jHi]) hU ⟨hl.le, hu.le⟩
  have hleft : (jLo : ℝ) < j := by
    by_contra h
    have he : j = (jLo : ℝ) := le_antisymm (le_of_not_gt h) hj.1
    rw [he] at hz
    linarith
  have hright : j < (jHi : ℝ) := by
    by_contra h
    have he : j = (jHi : ℝ) := le_antisymm hj.2 (le_of_not_gt h)
    rw [he] at hz
    linarith
  refine ⟨j, ⟨hleft, hright⟩, ?_, hz⟩
  exact hj.2.trans_lt (by norm_num [jHi, g])

#print axioms cubic_root_exists
#print axioms junction_exists

end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers
