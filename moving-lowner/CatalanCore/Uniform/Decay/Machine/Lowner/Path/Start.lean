module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Path.Bridge
public import CatalanCore.Uniform.Decay.Machine.Lowner.Path.Cone

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.PathAux

open Set
open EscapeAux
open scoped NNReal

theorem prepend_vertical {G : ℂ → ℝ} {δ x a : ℝ} (ha : 0 < a)
    (hstart : ∀ t ∈ Icc (0 : ℝ) 1, -δ < G ((x : ℂ) + ((a * t : ℝ) : ℂ) * Complex.I))
    {L : ℝ≥0} {η : ℝ → ℂ} {b : ℂ}
    (hη : LipschitzWith L η) (h0 : η 0 = (x : ℂ) + (a : ℂ) * Complex.I)
    (hpos : ∀ t ≥ 0, η t ∈ upperLevel G δ) (hb : 0 < b.im)
    (htail : ∀ t ≥ 1, η t = b + ((t - 1 : ℝ) : ℂ) * Complex.I) :
    ∃ (K : ℝ≥0) (γ : ℝ → ℂ), LipschitzWith K γ ∧ γ 0 = (x : ℂ) ∧
      (∀ t > (0 : ℝ), 0 < (γ t).im) ∧ (∀ t ≥ 0, -δ < G (γ t)) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ (0 : ℝ), |(γ t).re - x| ≤ B * |(γ t).im|) ∧
      (∀ t ≥ 2, γ t = b + ((t - 2 : ℝ) : ℂ) * Complex.I) := by
  let v : ℝ → ℂ := fun t => (x : ℂ) + ((a * t : ℝ) : ℂ) * Complex.I
  have hv : LipschitzWith ‖a‖₊ v := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    dsimp [v]
    rw [dist_eq_norm, show (x : ℂ) + ((a*s : ℝ) : ℂ)*Complex.I - ((x : ℂ) + ((a*t : ℝ) : ℂ)*Complex.I) = ((a*(s-t) : ℝ) : ℂ)*Complex.I by push_cast; ring]
    simp [norm_mul, ← Complex.ofReal_sub, Real.norm_eq_abs, abs_mul, Real.dist_eq]
  have hη' : LipschitzWith L (fun t : ℝ => η (t - 1)) := by
    simpa [Function.comp_def, sub_eq_add_neg] using hη.comp (lipschitz_affine 1 (-1))
  have he : v 1 = η (1 - 1) := by simpa [v] using h0.symm
  let γ : ℝ → ℂ := fun t => if t ≤ 1 then v t else η (t - 1)
  have hγ : LipschitzWith (‖a‖₊ + L) γ := lipschitz_paste hv hη' 1 he
  have hγstart : ∀ t ∈ Icc (0 : ℝ) 1, γ t = (x : ℂ) + ((a*t : ℝ) : ℂ)*Complex.I := by
    intro t ht
    simp only [γ, if_pos ht.2, v]
  have hγpos : ∀ t > (0 : ℝ), 0 < (γ t).im := by
    intro t ht
    dsimp only [γ]
    split_ifs with ht1
    · simpa [v] using mul_pos ha ht
    · exact (hpos (t - 1) (by linarith)).1
  have hγtail : ∀ t ≥ (2 : ℝ), γ t = b + ((t - 2 : ℝ) : ℂ) * Complex.I := by
    intro t ht
    have ht1 : ¬ t ≤ 1 := by linarith
    simp only [γ, if_neg ht1]
    rw [htail (t - 1) (by linarith)]
    congr 2
    push_cast
    ring
  refine ⟨_, γ, hγ, by simp [γ, v], hγpos, ?_, cone_of_vertical_start hγ.continuous (by norm_num) hγpos hγstart hγtail, hγtail⟩
  intro t ht
  dsimp only [γ]
  split_ifs with ht1
  · exact hstart t ⟨ht, ht1⟩
  · exact (hpos (t - 1) (by linarith)).2

end CatalanCore.Uniform.Decay.Machine.Lowner.PathAux
