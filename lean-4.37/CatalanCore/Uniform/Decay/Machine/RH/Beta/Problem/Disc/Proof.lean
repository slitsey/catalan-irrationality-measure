module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Assembly
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Displacement

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex CatalanMeasure.Parametric
open scoped NNReal

theorem disc_proof {P : Parameters} (hP : Admissible P) {j : ℕ} (hj : 0 < j) {t k d : ℂ} (hD : D (nominal P j) t k ≠ 0) (γ : ℝ → ℂ) (Λ : NNReal)
    (hγ : LipschitzWith Λ γ) (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1) (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).im) (α β : ℂ → ℝ) (hβ : ∀ z, 0 < β z) (hβc : ContinuousOn β (loop γ))
    (hK : ∀ ξ ∈ loop γ, ∀ η ∈ loop γ, ‖kernel (nominal P j) t k ξ η‖ ≤ α ξ * β η)
    (hd : ∃ r < (1 : ℝ), ∀ ξ ∈ loop γ, ‖d‖ * (2 * Λ) * (α ξ * β ξ * ‖density (nominal P j) ξ‖) ≤ r) :
    E P j t k d ≠ 0 := by
  have hw := (density_continuousOn (nominal P j)).mono
    (loop_subset_rootDomain_nonzero h0 h1 hi)
  exact disc_of_contour_representation hD hγ hw (contourFactor P j)
    (contourFactor_norm_le_one P j) (displacement_contour hP hj hγ h0 h1 hi)
    hβ hβc hK hd


#print axioms disc_proof
end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
