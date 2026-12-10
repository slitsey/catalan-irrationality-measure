module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Margin
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Potential

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Metric Complex

/-- A continuous upper extension of the sheet difference turns the pointwise
normal sign into a full collar neighborhood. -/
theorem upper_margin_of_sheet_difference {G : ℂ → ℝ} (hG : Continuous G)
    {Y A : ℂ → ℂ} {x : ℝ} (hA : ContinuousAt A (x : ℂ))
    (heq : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), 0 ≤ w.im → Y w = A w)
    (hpos : 0 < -(A x).im)
    (hzero : ∀ᶠ u : ℝ in 𝓝 x, G u = 0)
    (hder : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), 0 < w.im →
      HasDerivAt (fun s : ℝ => G ((w.re : ℂ) + (s : ℂ) * I)) (-(Y w).im) w.im) :
    ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 < z.im → z.im ^ 2 < G z := by
  let c : ℝ := -(A x).im / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hnormal : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), c < -(A w).im :=
    (Complex.continuous_im.continuousAt.comp hA).neg.eventually (Ioi_mem_nhds (by dsimp [c]; linarith))
  have hgood : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), 0 < w.im →
      ∃ d : ℝ, c < d ∧ HasDerivAt (fun s : ℝ => G ((w.re : ℂ) + (s : ℂ) * I)) d w.im := by
    filter_upwards [hnormal, heq, hder] with w hw he hd hwi
    exact ⟨-(Y w).im, by rw [he hwi.le]; exact hw, hd hwi⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨σ, hσ, hzeroB⟩ := Metric.eventually_nhds_iff.mp hzero
  let ρ : ℝ := min δ σ / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : 2 * ρ < δ := by dsimp [ρ]; linarith [min_le_left δ σ]
  have hρσ : ρ < σ := by dsimp [ρ]; linarith [min_le_right δ σ]
  apply eventually_upper_quadratic_margin hG hρ hc
  · intro u hu
    apply hzeroB
    simpa only [Real.dist_eq] using hu.trans hρσ
  · intro u t hu ht htρ
    let w : ℂ := (u : ℂ) + (t : ℂ) * I
    have hbound : dist w (x : ℂ) ≤ |u - x| + t := by
      rw [dist_eq_norm]
      have he : w - (x : ℂ) = ((u - x : ℝ) : ℂ) + (t : ℂ) * I := by dsimp [w]; push_cast; ring
      rw [he]
      have hh := norm_add_le (((u - x : ℝ) : ℂ)) ((t : ℂ) * I)
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, abs_of_pos ht] using hh
    have hwb : w ∈ ball (x : ℂ) δ := by
      apply hbound.trans_lt
      linarith
    have hwi : 0 < w.im := by simpa [w] using ht
    obtain ⟨d, hd, hDd⟩ := hb hwb hwi
    refine ⟨d, hd, ?_⟩
    simpa [w] using hDd

end CatalanCore.Uniform.Decay.Machine.RH
