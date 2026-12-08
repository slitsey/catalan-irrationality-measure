module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Path

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux

open Set MeasureTheory
open PathAux BallArcAux
open scoped NNReal ENNReal

theorem bounded_interval_weight {u : ℂ → ℝ} (hu : Continuous u) {d : ℝ} (hd : 0 ≤ d)
    {L : ℝ≥0} {γ : ℝ → ℂ} (hγ : LipschitzWith L γ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (weight u d) (pathOn γ (Icc 0 T)).measure := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hu.comp hγ.continuous).continuousOn
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hγ.continuous.norm.continuousOn
  apply bounded_piece hu.measurable hd (pathOn γ (Icc 0 T)) (bounded_length hγ T) (norm_nonneg (γ t)) (A := -u (γ s))
  rintro z ⟨r, hr, rfl⟩
  refine ⟨hmax hr, ?_⟩
  change -(-u (γ s)) ≤ u (γ r)
  have hm := hmin hr
  change u (γ s) ≤ u (γ r) at hm
  simpa only [neg_neg] using hm

/-- An exact four-piece representation supplies the tails for a symmetric field.
Only linear growth on the terminal upper ray remains to be checked. -/
theorem reflected_weight {u : ℂ → ℝ} (hu : Continuous u)
    (hsym : ∀ z : ℂ, u (star z) = u z) {d : ℝ} (hd : 0 ≤ d)
    {L : ℝ≥0} {γ : ℝ → ℂ} (hγ : LipschitzWith L γ) {x T : ℝ} (hT : 0 ≤ T)
    (htail : ∀ t ≥ T, γ t = (x : ℂ)+(t : ℂ)*Complex.I)
    {c A : ℝ} (hc : 0 < c)
    (hgap : ∀ t > T, c * |t| - A ≤ u ((x : ℂ)+(t : ℂ)*Complex.I)) :
    Integrable (weight u d) (reflectedContour γ).measure := by
  rw [reflectedContour_measure_split hγ.continuous hT htail]
  have hγ' : LipschitzWith L (fun t => star (γ t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa only [Complex.star_def, Complex.dist_conj_conj] using hγ.dist_le_mul s t
  have h1 := bounded_interval_weight hu hd hγ hT
  have h2 := unitRay_piece hu.measurable hd (pathOn (fun t : ℝ => (x : ℂ)+(t : ℂ)*Complex.I) (Ioi T))
    (x : ℂ) Complex.I (by simp) c A hc rfl hgap
  have h3 := bounded_interval_weight hu hd hγ' hT
  have h4 := unitRay_piece hu.measurable hd (pathOn (fun t : ℝ => (x : ℂ)+(t : ℂ)*(-Complex.I)) (Ioi T))
    (x : ℂ) (-Complex.I) (by simp) c A hc rfl (by
      intro t ht
      have he : (x : ℂ)+(t : ℂ)*(-Complex.I) = star ((x : ℂ)+(t : ℂ)*Complex.I) := by simp
      change c*|t|-A ≤ u ((x : ℂ)+(t : ℂ)*(-Complex.I))
      rw [he, hsym]
      exact hgap t ht)
  simp only [splitReflected, Contour.measure, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, integrable_add_measure]
  exact ⟨h1, h2, h3, h4⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux
