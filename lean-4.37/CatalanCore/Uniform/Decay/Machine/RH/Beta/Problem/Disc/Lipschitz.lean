module

public import Mathlib

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Metric
open scoped NNReal

/-- A complex function with continuous derivative is Lipschitz on each compact subset of its domain. -/
theorem lipschitzOn_compact_of_hasDerivAt {F F' : ℂ → ℂ} {U S : Set ℂ}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hd : ∀ z ∈ U, HasDerivAt F (F' z) z) (hc : ContinuousOn F' U) :
    ∃ C : ℝ≥0, LipschitzOnWith C F S := by
  obtain ⟨ε, hε, hεU⟩ := hS.exists_cthickening_subset_open hU hSU
  have hT : IsCompact (cthickening ε S) := hS.cthickening
  obtain ⟨N₀, hN₀⟩ := hT.exists_bound_of_continuousOn (hc.mono hεU)
  have hFc : ContinuousOn F S := fun z hz => (hd z (hSU hz)).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hFc
  let N := |N₀| + 1
  let M := |M₀| + 1
  let C := max N (2 * M / ε)
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 ≤ C := le_trans hN.le (le_max_left _ _)
  have hn : ∀ z ∈ cthickening ε S, ‖F' z‖ ≤ N := by
    intro z hz
    exact (hN₀ z hz).trans (by dsimp [N]; linarith [le_abs_self N₀])
  have hm : ∀ z ∈ S, ‖F z‖ ≤ M := by
    intro z hz
    exact (hM₀ z hz).trans (by dsimp [M]; linarith [le_abs_self M₀])
  refine ⟨⟨C, hC⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  change dist (F x) (F y) ≤ C * dist x y
  by_cases hxy : dist y x < ε
  · have hb : ball x ε ⊆ cthickening ε S :=
      (ball_subset_thickening hx ε).trans (thickening_subset_cthickening ε S)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hd z (hεU (hb hz))).hasDerivWithinAt)
      (fun z hz => hn z (hb hz)) (convex_ball x ε) (mem_ball_self hε) hxy
    have hh' : dist (F x) (F y) ≤ N * dist x y := by
      simpa only [dist_eq_norm, norm_sub_rev] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · have hxy' : ε ≤ dist x y := by simpa only [dist_comm] using le_of_not_gt hxy
    calc
      _ ≤ ‖F x‖ + ‖F y‖ := by simpa only [dist_eq_norm] using norm_sub_le (F x) (F y)
      _ ≤ 2 * M := by linarith [hm x hx, hm y hy]
      _ ≤ (2 * M / ε) * dist x y := by
        have hh := mul_le_mul_of_nonneg_left hxy' (div_nonneg (by positivity : 0 ≤ 2 * M) hε.le)
        have he : (2 * M / ε) * ε = 2 * M := div_mul_cancel₀ _ hε.ne'
        linarith
      _ ≤ C * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
