module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Escape.Connectivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux

open Set Filter Topology Metric InnerProductSpace
open scoped NNReal

theorem expansion_high {G : ℂ → ℝ} {R A c : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (he : ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → |G z - (2 * Real.pi * z.im - c)| ≤ A / ‖z‖) :
    ∃ H > 0, {z : ℂ | H ≤ z.im} ⊆ positiveUpper G := by
  let H := R + |c| + A + 2
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H, hH, ?_⟩
  intro z hz
  change H ≤ z.im at hz
  have hi : 0 < z.im := hH.trans_le hz
  have hn : z.im ≤ ‖z‖ := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
  have hn1 : 1 ≤ ‖z‖ := by dsimp [H] at hz; linarith [abs_nonneg c]
  have hnR : R ≤ ‖z‖ := by dsimp [H] at hz; linarith [abs_nonneg c]
  have hdiv : A / ‖z‖ ≤ A := (div_le_iff₀ (by positivity : 0 < ‖z‖)).mpr (by nlinarith)
  have herr := (abs_le.mp (he z hi.le hnR)).1
  have hpi := Real.two_le_pi
  have hc := le_abs_self c
  refine ⟨hi, ?_⟩
  dsimp [H] at hz
  nlinarith

theorem append_vertical {G : ℂ → ℝ} {H : ℝ}
    (hhigh : {z : ℂ | H ≤ z.im} ⊆ positiveUpper G)
    {p : ℂ} (hp : LipJoined (positiveUpper G) p ⟨0, H⟩) :
    ∃ K : ℝ≥0, ∃ γ : ℝ → ℂ, LipschitzWith K γ ∧ γ 0 = p ∧
      (∀ t ≥ 0, γ t ∈ positiveUpper G) ∧
      (∀ t ≥ 1, γ t = (⟨0, H⟩ : ℂ) + ((t - 1 : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨K, γ, hγ, h0, h1, hU⟩ := hp
  let b : ℂ := ⟨0, H⟩
  let δ : ℝ → ℂ := fun t => b + ((t - 1 : ℝ) : ℂ) * Complex.I
  have hδ : LipschitzWith 1 δ := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    dsimp [δ]
    rw [dist_eq_norm, show b + ((s - 1 : ℝ) : ℂ) * Complex.I - (b + ((t - 1 : ℝ) : ℂ) * Complex.I) = ((s - t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp [norm_mul, Real.dist_eq, ← Complex.ofReal_sub]
  have he : γ 1 = δ 1 := by simpa [δ, b] using h1
  refine ⟨K + 1, fun t => if t ≤ 1 then γ t else δ t, lipschitz_paste hγ hδ 1 he, ?_, ?_, ?_⟩
  · simpa using h0
  · intro t ht
    change (if t ≤ 1 then γ t else δ t) ∈ positiveUpper G
    split_ifs with ht1
    · exact hU t ⟨ht, ht1⟩
    · apply hhigh
      change H ≤ (b + ((t - 1 : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      change H ≤ H + (t - 1)
      linarith
  · intro t ht
    change (if t ≤ 1 then γ t else δ t) = δ t
    by_cases ht1 : t ≤ 1
    · have : t = 1 := le_antisymm ht1 ht
      subst t
      simpa using he
    · exact if_neg ht1

end CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux
