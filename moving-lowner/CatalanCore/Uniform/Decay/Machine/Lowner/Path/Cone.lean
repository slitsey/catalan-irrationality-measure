module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Escape

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.PathAux

open Set

/-- A vertical start and eventual vertical ray give the global crossing cone.
The middle compact path only needs continuity and positive height. -/
theorem cone_of_vertical_start {γ : ℝ → ℂ} (hc : Continuous γ) {x a T : ℝ} {b : ℂ}
    (hT : 1 ≤ T) (hpos : ∀ t > (0 : ℝ), 0 < (γ t).im)
    (hstart : ∀ t ∈ Icc (0 : ℝ) 1, γ t = (x : ℂ) + ((a * t : ℝ) : ℂ) * Complex.I)
    (htail : ∀ t ≥ T, γ t = b + ((t - T : ℝ) : ℂ) * Complex.I) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ (0 : ℝ), |(γ t).re - x| ≤ B * |(γ t).im| := by
  have hne : (Icc (1 : ℝ) T).Nonempty := ⟨1, le_rfl, hT⟩
  obtain ⟨s, hs, hsmin⟩ := isCompact_Icc.exists_isMinOn hne (Complex.continuous_im.comp hc).continuousOn
  obtain ⟨u, hu, humax⟩ := isCompact_Icc.exists_isMaxOn hne
    (((Complex.continuous_re.comp hc).sub continuous_const).abs).continuousOn
  let m := (γ s).im
  let M := |(γ u).re - x|
  have hm : 0 < m := hpos s (by linarith [hs.1])
  have hM : 0 ≤ M := abs_nonneg _
  let B := M / m
  have hB : 0 ≤ B := div_nonneg hM hm.le
  have hmid : ∀ t ∈ Icc (1 : ℝ) T, |(γ t).re - x| ≤ B * (γ t).im := by
    intro t ht
    have hl : m ≤ (γ t).im := hsmin ht
    have hr : |(γ t).re - x| ≤ M := humax ht
    have he : B * m = M := div_mul_cancel₀ M hm.ne'
    nlinarith [mul_le_mul_of_nonneg_left hl hB]
  refine ⟨B, hB, fun t ht => ?_⟩
  by_cases ht1 : t ≤ 1
  · rw [hstart t ⟨ht, ht1⟩]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero, abs_zero]
    exact mul_nonneg hB (abs_nonneg _)
  · have hi : 0 < (γ t).im := hpos t (by linarith)
    rw [abs_of_pos hi]
    by_cases htT : t ≤ T
    · exact hmid t ⟨by linarith, htT⟩
    · have hbase := hmid T ⟨hT, le_rfl⟩
      have hb : γ T = b := by simpa using htail T le_rfl
      rw [hb] at hbase
      rw [htail t (le_of_not_ge htT)]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, mul_one, add_zero]
      nlinarith [mul_nonneg hB (sub_nonneg.mpr (le_of_not_ge htT))]

end CatalanCore.Uniform.Decay.Machine.Lowner.PathAux
