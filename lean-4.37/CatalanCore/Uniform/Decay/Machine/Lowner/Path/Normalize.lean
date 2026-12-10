module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Path.Assembly

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.PathAux

open Set
open EscapeAux
open scoped NNReal

/-- Use height itself as the parameter on the final ray, so that the ray is
literally in the canonical form used by the contour tail estimates. -/
theorem normalize_ray {L : ℝ≥0} {γ : ℝ → ℂ} {b : ℂ}
    (hγ : LipschitzWith L γ) (hb : 0 < b.im)
    (htail : ∀ t ≥ (2 : ℝ), γ t = b + ((t - 2 : ℝ) : ℂ)*Complex.I) :
    ∃ (L' : ℝ≥0) (η : ℝ → ℂ), LipschitzWith L' η ∧ η 0 = γ 0 ∧
      (∀ t ≥ 0, ∃ s ≥ 0, η t = γ s ∧ (0 < t → 0 < s)) ∧
      (∀ t ≥ b.im, η t = (b.re : ℂ) + (t : ℂ)*Complex.I) := by
  let f : ℝ → ℂ := fun t => γ ((2 / b.im)*t)
  let g : ℝ → ℂ := fun t => (b.re : ℂ) + (t : ℂ)*Complex.I
  have hf : LipschitzWith (L * ‖2 / b.im‖₊) f := by
    simpa [f, Function.comp_def] using hγ.comp (lipschitz_affine (2 / b.im) 0)
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    dsimp [g]
    rw [dist_eq_norm, show (b.re : ℂ)+(s : ℂ)*Complex.I-((b.re : ℂ)+(t : ℂ)*Complex.I) = ((s-t : ℝ) : ℂ)*Complex.I by push_cast; ring]
    simp [← Complex.ofReal_sub, Real.dist_eq]
  have hbform : (b.re : ℂ) + (b.im : ℂ)*Complex.I = b := by apply Complex.ext <;> simp
  have hgb : γ 2 = b := by simpa using htail 2 le_rfl
  have he : f b.im = g b.im := by
    dsimp [f, g]
    rw [div_mul_cancel₀ 2 hb.ne', hgb, hbform]
  let η : ℝ → ℂ := fun t => if t ≤ b.im then f t else g t
  refine ⟨_, η, lipschitz_paste hf hg b.im he, ?_, ?_, ?_⟩
  · simp [η, f, hb.le]
  · intro t ht
    by_cases hti : t ≤ b.im
    · refine ⟨(2/b.im)*t, mul_nonneg (by positivity) ht, ?_, fun h => mul_pos (by positivity) h⟩
      simp only [η, if_pos hti, f]
    · have hs : 0 ≤ 2 + (t-b.im) := by linarith
      refine ⟨2+(t-b.im), hs, ?_, fun _ => by linarith⟩
      simp only [η, if_neg hti, g]
      rw [htail _ (by linarith)]
      apply Complex.ext <;> simp <;> ring
  · intro t ht
    by_cases hti : t ≤ b.im
    · have heq : t = b.im := le_antisymm hti ht
      subst t
      exact (if_pos le_rfl).trans he
    · exact if_neg hti

end CatalanCore.Uniform.Decay.Machine.Lowner.PathAux
