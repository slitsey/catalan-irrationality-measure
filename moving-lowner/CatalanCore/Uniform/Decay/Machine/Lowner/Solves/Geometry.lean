module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Basic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Tails

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux

open Set Filter Topology MeasureTheory
open PathAux BallArcAux
open scoped NNReal

theorem continuous_of_upper_symmetric {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im}) (hsym : ∀ z : ℂ, G (star z) = G z) : Continuous G := by
  let f : ℂ → ℂ := fun z => (z.re : ℂ)+((|z.im| : ℝ) : ℂ)*Complex.I
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfu : ∀ z : ℂ, f z ∈ {w : ℂ | 0 ≤ w.im} := by intro z; simpa [f] using abs_nonneg z.im
  have he : ∀ z : ℂ, G (f z) = G z := by
    intro z
    by_cases hi : 0 ≤ z.im
    · have hz : f z = z := by apply Complex.ext <;> simp [f, abs_of_nonneg hi]
      rw [hz]
    · have hz : f z = star z := by apply Complex.ext <;> simp [f, abs_of_neg (lt_of_not_ge hi), Complex.star_def]
      rw [hz, hsym]
  have h := hc.comp_continuous hf hfu
  simpa only [Function.comp_def, he] using h

/-- The expansion hypothesis gives linear growth on every sufficiently high
vertical ray; the bound is uniform in its real coordinate. -/
theorem growth_from_expansion {G : ℂ → ℝ} (hG : UpperEscapeHypotheses G) (δ : ℝ) :
    ∃ H ≥ (0 : ℝ), ∃ A : ℝ, ∀ x t : ℝ, H ≤ t →
      Real.pi * |t| - A ≤ G ((x : ℂ)+(t : ℂ)*Complex.I) + δ := by
  obtain ⟨R, hR, A, hA, c, he⟩ := hG.expansion
  let H := max R 1
  refine ⟨H, (by dsimp [H]; positivity), |c|+A+|δ|, ?_⟩
  intro x t ht
  have ht1 : 1 ≤ t := (le_max_right R 1).trans ht
  have hti : 0 ≤ t := by linarith
  let z : ℂ := (x : ℂ)+(t : ℂ)*Complex.I
  have hzi : z.im = t := by simp [z]
  have hn : t ≤ ‖z‖ := by simpa only [hzi, abs_of_nonneg hti] using Complex.abs_im_le_norm z
  have hn1 : 1 ≤ ‖z‖ := ht1.trans hn
  have hnR : R ≤ ‖z‖ := ((le_max_left R 1).trans ht).trans hn
  have herr := (abs_le.mp (he z (by simpa only [hzi] using hti) hnR)).1
  have hdiv : A / ‖z‖ ≤ A := (div_le_iff₀ (by positivity : 0 < ‖z‖)).mpr (by nlinarith)
  rw [hzi] at herr
  rw [abs_of_nonneg hti]
  change Real.pi*t-(|c|+A+|δ|) ≤ G z+δ
  nlinarith [Real.pi_pos, le_abs_self c, neg_abs_le δ]

theorem tails_from_expansion {G : ℂ → ℝ} (hG : UpperEscapeHypotheses G)
    (hsym : ∀ z : ℂ, G (star z) = G z) (δ : ℝ) {d : ℝ} (hd : 0 ≤ d)
    {L : ℝ≥0} {γ : ℝ → ℂ} (hγ : LipschitzWith L γ) {x T : ℝ} (hT : 0 < T)
    (htail : ∀ t ≥ T, γ t = (x : ℂ)+(t : ℂ)*Complex.I) :
    Integrable (weight (fun z => G z+δ) d) (reflectedContour γ).measure := by
  obtain ⟨H, hH, A, hbound⟩ := growth_from_expansion hG δ
  apply reflected_weight ((continuous_of_upper_symmetric hG.continuous hsym).add continuous_const)
    (fun z => by change G (star z)+δ = G z+δ; rw [hsym]) hd hγ (T := max T H) (le_trans hT.le (le_max_left _ _))
    (fun t ht => htail t ((le_max_left _ _).trans ht)) Real.pi_pos
  intro t ht
  exact hbound x t ((le_max_right _ _).trans ht.le)

end CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux
