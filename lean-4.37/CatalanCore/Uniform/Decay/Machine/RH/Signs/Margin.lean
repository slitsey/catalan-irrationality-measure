module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Collar
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Metric Complex

/-- Uniform positive inward derivative above a zero real trace supplies a
quadratic margin on an entire upper neighborhood. -/
theorem eventually_upper_quadratic_margin {F : ℂ → ℝ} (hF : Continuous F)
    {x ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hzero : ∀ u : ℝ, |u - x| < ρ → F u = 0)
    (hder : ∀ u t : ℝ, |u - x| < ρ → 0 < t → t < ρ →
      ∃ d : ℝ, c < d ∧ HasDerivAt (fun s : ℝ => F ((u : ℂ) + (s : ℂ) * I)) d t) :
    ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 < z.im → z.im ^ 2 < F z := by
  let ε : ℝ := min ρ c / 2
  have hε : 0 < ε := div_pos (lt_min hρ hc) (by norm_num)
  have hερ : ε < ρ := by dsimp [ε]; linarith [min_le_left ρ c]
  have hεc : ε < c := by dsimp [ε]; linarith [min_le_right ρ c]
  filter_upwards [ball_mem_nhds (x : ℂ) hε] with z hz hzim
  have hdist : ‖z - (x : ℂ)‖ < ε := by simpa only [mem_ball, dist_eq_norm] using hz
  have hre : |z.re - x| < ρ := by
    have hh := Complex.abs_re_le_norm (z - (x : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at hh
    exact hh.trans_lt (hdist.trans hερ)
  have himε : z.im < ε := by
    have hh := Complex.abs_im_le_norm (z - (x : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hh
    exact (le_abs_self _).trans_lt (hh.trans_lt hdist)
  let f : ℝ → ℝ := fun s => F ((z.re : ℂ) + (s : ℂ) * I)
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have hD (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) z.im)) :
      ∃ d : ℝ, c < d ∧ HasDerivAt f d t := by
    rw [interior_Icc] at ht
    exact hder z.re t hre ht.1 (ht.2.trans (himε.trans hερ))
  have hdiff : DifferentiableOn ℝ f (interior (Icc (0 : ℝ) z.im)) := by
    intro t ht
    obtain ⟨d, hd, hDt⟩ := hD t ht
    exact hDt.differentiableAt.differentiableWithinAt
  have hlt : ∀ t ∈ interior (Icc (0 : ℝ) z.im), c < deriv f t := by
    intro t ht
    obtain ⟨d, hd, hDt⟩ := hD t ht
    rwa [hDt.deriv]
  have hh := (convex_Icc (0 : ℝ) z.im).mul_sub_lt_image_sub_of_lt_deriv hfc.continuousOn hdiff hlt
    (0 : ℝ) ⟨le_rfl, hzim.le⟩ z.im ⟨hzim.le, le_rfl⟩ hzim
  have hq : (z.re : ℂ) + (z.im : ℂ) * I = z := by apply Complex.ext <;> simp
  have hf0 : f 0 = 0 := by simpa [f] using hzero z.re hre
  have hf1 : f z.im = F z := by simp only [f, hq]
  rw [sub_zero, hf0, hf1, sub_zero] at hh
  have hzic : z.im < c := himε.trans hεc
  nlinarith

end CatalanCore.Uniform.Decay.Machine.RH

