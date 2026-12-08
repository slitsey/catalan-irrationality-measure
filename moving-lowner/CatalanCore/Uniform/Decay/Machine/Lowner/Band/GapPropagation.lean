module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.PolynomialJump

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

/-- Each charge gives an exact relation between arbitrary points of its two
adjacent gaps. All side conditions are algebraic factors or gap locations. -/
theorem rawPhase_gap_difference_of_E_factor (d : Data) (c : BandCertificate d)
    (h : d.Admissible) {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {a : ℝ} (ha : ∀ r ∈ d.roots, a ≠ r) {R : Polynomial ℝ} {m : ℕ}
    (hE : d.E = (X-C a)^m*R) (hR : R.eval a ≠ 0) (pole : Bool)
    (hu : if pole then CoverAux.eval d.N (a : ℂ)+d.yExtension a (rawLift d a) ≠ 0
      else CoverAux.eval d.N (a : ℂ)-d.yExtension a (rawLift d a) ≠ 0)
    {G₁ G₂ : Set ℝ} (hG₁ : IsPreconnected G₁) (hG₂ : IsPreconnected G₂)
    (hu₁ : G₁ ⊆ baseUncharged d) (hu₂ : G₂ ⊆ baseUncharged d)
    (ho₁ : ∀ x ∈ G₁, ∀ iv ∈ c.bands, x ∉ Ioo iv.1 iv.2)
    (ho₂ : ∀ x ∈ G₂, ∀ iv ∈ c.bands, x ∉ Ioo iv.1 iv.2)
    (hl : ∀ᶠ x in 𝓝[<] a, x ∈ G₁) (hr : ∀ᶠ x in 𝓝[>] a, x ∈ G₂) :
    ∀ x ∈ G₁, ∀ y ∈ G₂, (rawPhase d Θ x).im-(rawPhase d Θ y).im =
      (if pole then -(m : ℝ) else (m : ℝ))*Real.pi/2 := by
  intro x hx y hy
  apply charged_raw_gap_jump_of_E_factor d h hΘ hexp ha hE hR pole hu
  · filter_upwards [hl] with t ht
    exact rawPhase_constant_on_gap d c h hΘ.continuousOn hexp hG₁ hu₁ ho₁ hx t ht
  · filter_upwards [hr] with t ht
    exact rawPhase_constant_on_gap d c h hΘ.continuousOn hexp hG₂ hu₂ ho₂ hy t ht

#print axioms rawPhase_gap_difference_of_E_factor

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
