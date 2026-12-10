module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroGauge

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology CatalanMeasure.Parametric

theorem zero_correction_exponential_bound (P : Parameters) (G : Fin 4 → ℂ → ℂ)
    (hG : ∀ a, AnalyticAt ℂ (G a) 0) :
    ∃ c > (0 : ℝ), ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j : ℕ,
      ‖Complex.exp (((P.n0 * j : ℝ) : ℂ) * (G 2 z - G 3 z))‖ ≤ Real.exp (c * j) := by
  let M : ℝ := ‖G 2 0 - G 3 0‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), ‖G 2 z - G 3 z‖ < M :=
    ((hG 2).continuousAt.sub (hG 3).continuousAt).norm.eventually
      (gt_mem_nhds (by dsimp [M]; linarith : ‖G 2 0 - G 3 0‖ < M))
  refine ⟨((P.n0 : ℝ) + 1) * M, by positivity, ?_⟩
  filter_upwards [hnear] with z hz
  intro j
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hRe : (G 2 z - G 3 z).re ≤ M := (Complex.re_le_norm _).trans hz.le
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hn : (0 : ℝ) ≤ P.n0 := Nat.cast_nonneg P.n0
  calc
    _ ≤ (P.n0 : ℝ) * j * M := mul_le_mul_of_nonneg_left hRe (mul_nonneg hn hj)
    _ ≤ _ := by nlinarith [mul_nonneg hM.le hj]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
