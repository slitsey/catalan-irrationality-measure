module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.CbCoefficient

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex Metric
open CatalanMeasure.Parametric

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- A nonempty initial segment of the prescribed ray lies in the negative lens phase. -/
theorem exists_negative_lens_ray : ∃ r : ℝ, 0 < r ∧
    ∀ s ∈ Ioc (0 : ℝ) r, C.lensPhase (C.cb + s * Complex.exp (Real.pi / 3 * I)) < 0 := by
  obtain ⟨A, hA, hA0, hfactor⟩ := C.lensPhase_cb_factor
  obtain ⟨hre0, him0⟩ := C.lensPhase_cb_coefficient hA hA0 hfactor
  let u : ℂ := Complex.exp ((Real.pi / 6 : ℝ) * I)
  have huRe : 0 < u.re := by
    dsimp [u]
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_six]
    positivity
  have huIm : 0 < u.im := by
    dsimp [u]
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_six]
    norm_num
  have hu2 : u ^ 2 = Complex.exp (Real.pi / 3 * I) := by
    dsimp [u]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hu3 : u ^ 3 = I := by
    dsimp [u]
    rw [← Complex.exp_natCast_mul]
    convert Complex.exp_pi_div_two_mul_I using 1
    congr 1
    push_cast
    ring
  let w : ℝ → ℂ := fun s => (Real.sqrt s : ℂ) * u
  have hwT : Tendsto w (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hc : Continuous w := by dsimp [w]; fun_prop
    simpa [w] using hc.tendsto 0
  have hapos : ∀ᶠ v in 𝓝 (0 : ℂ), 0 < (A v).im :=
    (Complex.continuous_im.continuousAt.comp hA.continuousAt).eventually
      (Ioi_mem_nhds him0)
  have hnegative : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), 0 < s →
      C.lensPhase (C.cb + s * Complex.exp (Real.pi / 3 * I)) < 0 := by
    filter_upwards [hwT.eventually hfactor, hwT.eventually hapos] with s hf hpos hs
    have hwRe : 0 ≤ (w s).re := by
      dsimp [w]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) huRe.le
    have hwIm : 0 ≤ (w s).im := by
      dsimp [w]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) huIm.le
    have hw2 : w s ^ 2 = (s : ℂ) * Complex.exp (Real.pi / 3 * I) := by
      dsimp [w]
      rw [mul_pow, hu2, ← Complex.ofReal_pow, Real.sq_sqrt hs.le]
    have hh := hf hwRe hwIm
    rw [hw2] at hh
    dsimp [w] at hh
    rw [mul_pow, hu3, ← Complex.ofReal_pow, mul_assoc, Complex.re_ofReal_mul] at hh
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at hh
    rw [hh]
    exact mul_neg_of_pos_of_neg (pow_pos (Real.sqrt_pos.mpr hs) 3) (neg_neg_of_pos hpos)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hnegative
  refine ⟨δ / 2, by positivity, ?_⟩
  intro s hs
  apply hb
  · rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    linarith [hs.2]
  · exact hs.1

end Curve
end CatalanCore.Uniform.Decay.Machine.RH

