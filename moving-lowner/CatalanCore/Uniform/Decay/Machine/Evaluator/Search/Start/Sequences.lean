module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Approx
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux
open Filter Topology

 theorem centers_converge (y₀ : Gaussian) (z : ℂ) :
    ∃ c : ℕ → Gaussian, Tendsto (fun M => toC (c M)) atTop (𝓝 z) ∧
      ∀ᶠ M : ℕ in atTop, c M ∈ candidates y₀ M := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt ‖z - toC y₀‖
  have hprops (M : ℕ) (hm : N + 1 ≤ M) : 0 < M ∧ ‖z - toC y₀‖ ≤ (M : ℝ) := by
    refine ⟨lt_of_lt_of_le (Nat.zero_lt_succ N) hm, ?_⟩
    have hm' : (N : ℝ) ≤ M := by exact_mod_cast Nat.le_of_succ_le hm
    exact hN.le.trans hm'
  let c : ℕ → Gaussian := fun M => if hm : N + 1 ≤ M then
    Classical.choose (candidates_near y₀ M (hprops M hm).1 z (hprops M hm).2) else y₀
  have hgood : ∀ᶠ M : ℕ in atTop, c M ∈ candidates y₀ M ∧
      dist (toC (c M)) z ≤ (2 : ℝ) / M := by
    filter_upwards [eventually_ge_atTop (N + 1)] with M hm
    dsimp [c]
    rw [dif_pos hm]
    obtain ⟨hc, hd⟩ := Classical.choose_spec (candidates_near y₀ M (hprops M hm).1 z (hprops M hm).2)
    exact ⟨hc, by simpa only [dist_eq_norm, norm_sub_rev] using hd⟩
  refine ⟨c, ?_, hgood.mono (fun M h => h.1)⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (Filter.Eventually.of_forall fun M => dist_nonneg)
    (hgood.mono (fun M h => h.2))
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

 theorem radii_converge (R : ℝ) (hR : 0 ≤ R) :
    ∃ k : ℕ → ℕ, Tendsto (fun M => (((k M : ℚ) / M : ℚ) : ℝ)) atTop (𝓝 R) ∧
      ∀ᶠ M : ℕ in atTop, k M ∈ List.range (3 * M ^ 2 + 1) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hprops (M : ℕ) (hm : N + 1 ≤ M) : 0 < M ∧ R ≤ (M : ℝ) := by
    refine ⟨lt_of_lt_of_le (Nat.zero_lt_succ N) hm, ?_⟩
    have hm' : (N : ℝ) ≤ M := by exact_mod_cast Nat.le_of_succ_le hm
    exact hN.le.trans hm'
  let k : ℕ → ℕ := fun M => if hm : N + 1 ≤ M then
    Classical.choose (radius_near M (hprops M hm).1 R hR (hprops M hm).2) else 0
  have hgood : ∀ᶠ M : ℕ in atTop, k M ∈ List.range (3 * M ^ 2 + 1) ∧
      dist ((((k M : ℚ) / M : ℚ) : ℝ)) R ≤ (1 : ℝ) / M := by
    filter_upwards [eventually_ge_atTop (N + 1)] with M hm
    dsimp [k]
    rw [dif_pos hm]
    obtain ⟨hk, hl, hu⟩ := Classical.choose_spec (radius_near M (hprops M hm).1 R hR (hprops M hm).2)
    refine ⟨hk, ?_⟩
    push_cast at hl hu
    rw [Real.dist_eq]
    push_cast
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  refine ⟨k, ?_, hgood.mono (fun M h => h.1)⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (Filter.Eventually.of_forall fun M => dist_nonneg)
    (hgood.mono (fun M h => h.2))
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
