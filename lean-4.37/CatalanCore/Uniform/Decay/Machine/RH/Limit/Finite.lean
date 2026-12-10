module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Matrix

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- A finite family of positive real numbers has a positive common lower bound. -/
theorem finite_pos_lower {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) : ∃ δ > 0, ∀ i ∈ s, δ ≤ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s his ih =>
    obtain ⟨δ, hδ, hδa⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    refine ⟨min δ (a i), lt_min hδ (ha i (Finset.mem_insert_self _ _)), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hδa j hj)

/-- An operator norm perturbation bound tending to zero implies entrywise matrix convergence. -/
theorem matrix_tendsto_of_norm_sub_le {m : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin m) (Fin m) ℂ}
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hA : ∀ n, ‖A n - B‖ ≤ e n) : Tendsto A atTop (𝓝 B) := by
  apply tendsto_pi_nhds.mpr
  intro r
  apply tendsto_pi_nhds.mpr
  intro s
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) _ he
  intro n
  exact (Matrix.norm_apply_le_linfty_opNorm (A n - B) r s).trans (hA n)

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof
