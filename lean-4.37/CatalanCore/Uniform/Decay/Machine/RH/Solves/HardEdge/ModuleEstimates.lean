module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.RealBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

/-- Complementary row and inverse-row orders produce only one inverse-root factor in a quotient. -/
theorem mixed_row_product_bound (v : Fin 4 → ℂ) (M : Mat) (A B t : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hv : ∀ r, ‖v r‖ ≤ if r = 2 then A * t else A)
    (hM : ∀ r a, ‖M r a‖ ≤ if r = 2 then B else B * t) :
    ‖v ᵥ* M‖ ≤ 4 * A * B * t := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  change ‖∑ r : Fin 4, v r * M r a‖ ≤ _
  calc
    _ ≤ ∑ r : Fin 4, ‖v r * M r a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, A * B * t := by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_mul]
      have hvr := hv r
      have hmr := hM r a
      by_cases hr : r = 2
      · simp only [if_pos hr] at hvr hmr
        exact (mul_le_mul hvr hmr (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · simp only [if_neg hr] at hvr hmr
        exact (mul_le_mul hvr hmr (norm_nonneg _) hA).trans_eq (by ring)
    _ = _ := by simp <;> ring

/-- A continuous variable bound transfers from both nonreal faces to the real line. -/
theorem norm_le_continuous_of_nonreal {E : Type*} [NormedAddCommGroup E]
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} {b : ℂ → ℝ}
    (hf : ContinuousOn f U) (hb : ContinuousOn b U)
    (hle : ∀ z ∈ U, z.im ≠ 0 → ‖f z‖ ≤ b z) : ∀ z ∈ U, ‖f z‖ ≤ b z := by
  intro z hz
  haveI : NeBot (𝓝[{w : ℂ | w.im ≠ 0}] z) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_nonreal z)
  have hft : Tendsto (fun w => ‖f w‖) (𝓝[{w : ℂ | w.im ≠ 0}] z) (𝓝 ‖f z‖) := ((hf z hz).continuousAt (hU.mem_nhds hz)).norm.tendsto.mono_left nhdsWithin_le_nhds
  have hbt : Tendsto b (𝓝[{w : ℂ | w.im ≠ 0}] z) (𝓝 (b z)) := ((hb z hz).continuousAt (hU.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto hft hbt
  have hnear : ∀ᶠ w in 𝓝[{w : ℂ | w.im ≠ 0}] z, w ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hz)
  filter_upwards [hnear, self_mem_nhdsWithin] with w hw him
  exact hle w hw him

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

