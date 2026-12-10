module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Contour

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Filter Topology MeasureTheory Complex
open scoped NNReal

/-- The weighted loop estimate annihilates every solution of the contour fixed-point equation. -/
theorem weighted_contour_contraction {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    {u : ℂ → ℂ} (hu : ContinuousOn u (loop γ)) {α β : ℂ → ℝ}
    (hβc : ContinuousOn β (loop γ)) (hβ : ∀ z, 0 < β z) {K : ℂ → ℂ → ℂ} {w : ℂ → ℂ}
    (hK : ∀ ξ ∈ loop γ, ∀ η ∈ loop γ, ‖K ξ η‖ ≤ α ξ * β η)
    {c d : ℂ} (hc : ‖c‖ ≤ 1) {r : ℝ} (hr : r < 1)
    (hd : ∀ ξ ∈ loop γ, ‖d‖ * (2 * Λ) * (α ξ * β ξ * ‖w ξ‖) ≤ r)
    (heq : ∀ η ∈ loop γ, u η = (-d * c) * contourIntegral γ (fun ξ => u ξ * K ξ η * w ξ)) :
    ∀ η ∈ loop γ, u η = 0 := by
  have hα : ∀ ξ ∈ loop γ, 0 ≤ α ξ := by
    intro ξ hξ
    have hb := hK ξ hξ (γ 0) (path_mem_loop γ (by constructor <;> norm_num))
    have hpos := hβ (γ 0)
    have hn := norm_nonneg (K ξ (γ 0))
    nlinarith
  apply eq_zero_of_weighted_contraction (isCompact_loop hγ.continuous) (loop_nonempty γ) hu hβc
    (fun z _ => hβ z) hr
  intro M hM hbound η hη
  let f : ℂ → ℂ := fun ξ => (-d * c) * (u ξ * K ξ η * w ξ)
  have hpoint : ∀ ξ ∈ loop γ, ‖f ξ‖ * Λ ≤ r * M * β η / 2 := by
    intro ξ hξ
    have hαξ := hα ξ hξ
    have hβξ := hβ ξ
    have hβη := hβ η
    have huξ := hbound ξ hξ
    have hKξη := hK ξ hξ η hη
    calc
      _ ≤ (‖d‖ * 1) * ((M * β ξ) * (α ξ * β η) * ‖w ξ‖) * Λ := by
        dsimp [f]
        simp only [norm_mul, norm_neg]
        gcongr
      _ = (‖d‖ * (2 * Λ) * (α ξ * β ξ * ‖w ξ‖)) * (M * β η) / 2 := by ring
      _ ≤ r * M * β η / 2 := by
        have hh := mul_le_mul_of_nonneg_right (hd ξ hξ) (mul_nonneg hM hβη.le)
        nlinarith
  have huInt := pathIntegral_norm_le_of_speed hγ f
    (fun s hs => hpoint _ (path_mem_loop γ hs))
  have hlInt := pathIntegral_norm_le_of_speed (reflectedPath_lipschitz hγ) f
    (fun s hs => hpoint _ (reflectedPath_mem_loop γ hs))
  rw [heq η hη, ← contourIntegral_const_mul]
  change ‖contourIntegral γ f‖ ≤ _
  exact (norm_sub_le _ _).trans (by change ‖pathIntegral γ f‖ + ‖pathIntegral (reflectedPath γ) f‖ ≤ _; linarith)

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
