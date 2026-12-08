module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Escape.Tail

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open Set InnerProductSpace
open scoped NNReal

/-- The positive part of the open upper half-plane. -/
abbrev PositiveUpper (G : ℂ → ℝ) : Set ℂ := EscapeAux.positiveUpper G

/-- Analytic hypotheses for escape to infinity, independent of any design or free arc.
The vertical condition is only required beyond a fixed vertical strip; it follows from
strict increase on vertical segments outside a sufficiently large compact set. -/
structure UpperEscapeHypotheses (G : ℂ → ℝ) : Prop where
  continuous : ContinuousOn G {z | 0 ≤ z.im}
  harmonic : HarmonicOnNhd G (PositiveUpper G)
  boundary : ∀ x : ℝ, G (x : ℂ) ≤ 0
  expansion : ∃ R > 0, ∃ A ≥ 0, ∃ c : ℝ,
    ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → |G z - (2 * Real.pi * z.im - c)| ≤ A / ‖z‖
  vertical : ∃ R : ℝ, ∀ x : ℝ, R ≤ |x| → StrictMonoOn (fun y : ℝ => G ⟨x, y⟩) (Ioi 0)

/-- Lemma 2.1: the positive region contains a high half-plane and is path connected. -/
theorem UpperEscapeHypotheses.pathConnected {G : ℂ → ℝ} (h : UpperEscapeHypotheses G) :
    IsPathConnected (PositiveUpper G) ∧ ∃ H > 0, {z : ℂ | H ≤ z.im} ⊆ PositiveUpper G := by
  obtain ⟨R, hR, A, hA, c, he⟩ := h.expansion
  obtain ⟨H, hH, hhigh⟩ := EscapeAux.expansion_high hR hA he
  obtain ⟨S, hS⟩ := h.vertical
  exact ⟨EscapeAux.positiveUpper_pathConnected h.continuous h.harmonic h.boundary hH hhigh
    (fun x hx => (hS x hx).monotoneOn), H, hH, hhigh⟩

/-- Every positive point has a globally Lipschitz escape path. After time one it is
a unit-speed upward vertical ray. The local Lipschitz conclusion is in the exact
parameter domain used by `AllowedContour`; a free arc may be joined before this path. -/
theorem UpperEscapeHypotheses.exists_escape {G : ℂ → ℝ} (h : UpperEscapeHypotheses G)
    {p : ℂ} (hp : p ∈ PositiveUpper G) :
    ∃ (K : ℝ≥0) (γ : ℝ → ℂ) (b : ℂ),
      LipschitzWith K γ ∧ LocallyLipschitzOn (Ici 0) γ ∧ γ 0 = p ∧
      (∀ t ≥ 0, γ t ∈ PositiveUpper G) ∧ 0 < b.im ∧
      (∀ t ≥ 1, γ t = b + ((t - 1 : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨R, hR, A, hA, c, he⟩ := h.expansion
  obtain ⟨H, hH, hhigh⟩ := EscapeAux.expansion_high hR hA he
  obtain ⟨S, hS⟩ := h.vertical
  have hj := EscapeAux.all_join_high h.continuous h.harmonic h.boundary hH hhigh
    (fun x hx => (hS x hx).monotoneOn) hp
  obtain ⟨K, γ, hγ, h0, hpos, htail⟩ := EscapeAux.append_vertical hhigh hj
  exact ⟨K, γ, ⟨0, H⟩, hγ, hγ.locallyLipschitz.locallyLipschitzOn, h0, hpos, hH, htail⟩

#print axioms UpperEscapeHypotheses.pathConnected
#print axioms UpperEscapeHypotheses.exists_escape

end CatalanCore.Uniform.Decay.Machine.Lowner
