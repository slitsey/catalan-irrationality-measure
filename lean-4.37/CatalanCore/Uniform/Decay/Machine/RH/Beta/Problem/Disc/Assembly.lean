module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.FixedPoint

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex Polynomial Matrix
open scoped NNReal

theorem disc_of_contour_representation {P : CatalanMeasure.Parametric.Parameters} {j : ℕ} {t k d : ℂ}
    (hD : D (nominal P j) t k ≠ 0)
    {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ) {w : ℂ → ℂ}
    (hw : ContinuousOn w (loop γ)) (c₀ : ℂ) (hc : ‖c₀‖ ≤ 1)
    (hL : ∀ r c : Fin (nominal P j).n, L P j r c = c₀ * contourIntegral γ (fun z =>
      (Chebyshev.T ℂ ((r:ℤ)-(nominal P j).g)).eval z*z^(c:ℕ)*w z))
    {α β : ℂ → ℝ} (hβ : ∀ z, 0 < β z) (hβc : ContinuousOn β (loop γ))
    (hK : ∀ ξ ∈ loop γ, ∀ η ∈ loop γ, ‖kernel (nominal P j) t k ξ η‖ ≤ α ξ*β η)
    (hd : ∃ r < 1, ∀ ξ ∈ loop γ, ‖d‖*(2*Λ)*(α ξ*β ξ*‖w ξ‖) ≤ r) : E P j t k d ≠ 0 := by
  obtain ⟨r,hr,hd⟩ := hd
  apply det_perturbed_ne_zero_of_row hD
  intro x hx
  have hz := weighted_contour_contraction hγ (continuous_rowFunction _ x).continuousOn
    hβc hβ hK hc hr hd (fun η _ => row_contour_fixedpoint hD hγ hw c₀ hL x hx η)
  exact row_displacement_eq_zero_of_contour hγ hw c₀ hL x hz

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
