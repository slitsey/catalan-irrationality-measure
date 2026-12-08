module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Path.Split

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open Set Filter Topology
open PathAux
open CatalanCore.Uniform.Decay.Class
open scoped NNReal

theorem reflectedContour_upper_level {γ : ℝ → ℂ} {G : ℂ → ℝ} {δ : ℝ}
    (hi : ∀ t > (0 : ℝ), 0 < (γ t).im) (hG : ∀ t ≥ 0, -δ < G (γ t)) :
    ∀ s ∈ (reflectedContour γ).support, 0 ≤ s.1.im → 0 ≤ G s.1 + δ := by
  rintro s ⟨p, hp, hs⟩ hsi
  simp only [reflectedContour, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨t, ht, rfl⟩ := hs
    change 0 ≤ G (γ t) + δ
    have := hG t (le_of_lt ht)
    linarith
  · obtain ⟨t, ht, rfl⟩ := hs
    change 0 ≤ (star (γ t)).im at hsi
    have h := hi t ht
    simp only [Complex.star_def, Complex.conj_im] at hsi
    linarith

/-- The full contour from a connected free arc, with generic negative crossing,
level loss at most δ, and an exact finite-piece arclength representation. -/
theorem exists_allowedContour (D : ClassDRationalDesign) {G : ℂ → ℝ}
    (hG : UpperEscapeHypotheses G) {J : ℝ} (hJ : J < 0) {K : Set ℂ}
    (hK : FreeArcHypotheses G J K) {δ : ℝ} (hδ : 0 < δ)
    {V : Set ℝ} (hV : V ∈ 𝓝 J) :
    ∃ (x₀ : ℝ) (Γ : Contour), x₀ ∈ V ∧ x₀ < 0 ∧
      AllowedContour D (resolve D x₀) Γ ∧
      (∀ s ∈ Γ.support, 0 ≤ s.1.im → 0 ≤ G s.1 + δ) ∧
      ∃ (L : ℝ≥0) (γ : ℝ → ℂ) (x T : ℝ),
        LipschitzWith L γ ∧ 0 < T ∧ Γ = reflectedContour γ ∧
        (∀ t ≥ T, γ t = (x : ℂ)+(t : ℂ)*Complex.I) ∧
        Γ.measure = (splitReflected γ x T).measure ∧
        (∀ p ∈ splitReflected γ x T, FinitePiece p) := by
  obtain ⟨x₀, L, γ, b, hxV, hxneg, hxgood, hγ, hγ0, hγpos, hγlevel, ⟨B, hB, hcone⟩, hb, htail⟩ :=
    whole_path D hG hJ hK hδ hV
  obtain ⟨L', η, hη, hη0, htrace, hηtail⟩ := normalize_ray hγ hb htail
  have hη0' : η 0 = (x₀ : ℂ) := hη0.trans hγ0
  have hηpos : ∀ t > (0 : ℝ), 0 < (η t).im := by
    intro t ht
    obtain ⟨s, hs, he, hspos⟩ := htrace t ht.le
    rw [he]
    exact hγpos s (hspos ht)
  have hηlevel : ∀ t ≥ 0, -δ < G (η t) := by
    intro t ht
    obtain ⟨s, hs, he, _⟩ := htrace t ht
    rw [he]
    exact hγlevel s hs
  have hηcone : ∀ t ≥ (0 : ℝ), |(η t).re-x₀| ≤ B*|(η t).im| := by
    intro t ht
    obtain ⟨s, hs, he, _⟩ := htrace t ht
    rw [he]
    exact hcone s hs
  have hallowed : AllowedContour D (resolve D x₀) (reflectedContour η) := by
    refine ⟨by simpa using hxneg, by simpa using hxgood, η,
      hη.locallyLipschitz.locallyLipschitzOn, by simpa using hη0', hηpos, ?_, ?_, rfl⟩
    · exact ⟨B, hB, by simpa using hηcone⟩
    · refine ⟨b.im, hb, (b.re : ℂ)+(b.im : ℂ)*Complex.I, by simpa using hb, ?_⟩
      intro t ht
      rw [hηtail t ht]
      push_cast
      ring
  exact ⟨x₀, reflectedContour η, hxV, hxneg, hallowed,
    reflectedContour_upper_level hηpos hηlevel, L', η, b.re, b.im, hη, hb, rfl,
    hηtail, reflectedContour_measure_split hη.continuous hb.le hηtail,
    splitReflected_finite hη b.re b.im⟩

#print axioms exists_allowedContour
#print axioms reflectedContour_upper_level
#print axioms PathAux.unitRay_piece

end CatalanCore.Uniform.Decay.Machine.Lowner
