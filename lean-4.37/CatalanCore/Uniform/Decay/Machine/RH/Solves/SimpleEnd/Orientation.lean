module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology

theorem imaginary_coordinate_estimate {f : ℂ → ℂ} {e c : ℝ}
    (hf : AnalyticAt ℂ f (e : ℂ)) (hdf : deriv f e = (c : ℂ)) (hc : c ≠ 0)
    (hstar : ∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z)) :
    ∀ᶠ z in 𝓝 (e : ℂ), |(f z).im - c * z.im| ≤ |c| / 2 * |z.im| := by
  have hstrict : HasStrictDerivAt f (c : ℂ) (e : ℂ) := by
    rw [← hdf]
    exact hf.hasStrictDerivAt
  have hbound := hstrict.hasStrictFDerivAt.isLittleO.bound
    (half_pos (abs_pos.mpr hc))
  have ht : Tendsto (fun z : ℂ => (z, star z)) (𝓝 (e : ℂ)) (𝓝 ((e : ℂ), (e : ℂ))) := by
    have hi : ContinuousAt (fun z : ℂ => z) (e : ℂ) := continuousAt_id
    have hs : ContinuousAt (fun z : ℂ => star z) (e : ℂ) := continuous_star.continuousAt
    simpa using (hi.prodMk hs).tendsto
  filter_upwards [ht.eventually hbound, hstar] with z hz hstar
  have hnorm : ‖f z - f (star z) - (z - star z) * (c : ℂ)‖ ≤
      |c| / 2 * ‖z - star z‖ := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hz
  have hn : ‖z - star z‖ = 2 * |z.im| := by
    have he : z - star z = ((2 * z.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp <;> ring
    rw [he]
    simp [norm_mul, abs_mul]
  have him : (f z - f (star z) - (z - star z) * (c : ℂ)).im =
      2 * ((f z).im - c * z.im) := by
    rw [hstar]
    simp [Complex.mul_im]
    ring
  have hi := Complex.abs_im_le_norm (f z - f (star z) - (z - star z) * (c : ℂ))
  rw [him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hi
  rw [hn] at hnorm
  linarith

theorem coordinate_upper_orientation {f : ℂ → ℂ} {e c : ℝ}
    (hf : AnalyticAt ℂ f (e : ℂ)) (hdf : deriv f e = (c : ℂ)) (hc : 0 < c)
    (hstar : ∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z)) :
    ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → 0 < (f z).im := by
  filter_upwards [imaginary_coordinate_estimate hf hdf hc.ne' hstar] with z hz
  intro hzim
  rw [abs_of_pos hc, abs_of_pos hzim] at hz
  have hlow := (abs_le.mp hz).1
  nlinarith [mul_pos hc hzim]

theorem coordinate_lower_orientation {f : ℂ → ℂ} {e c : ℝ}
    (hf : AnalyticAt ℂ f (e : ℂ)) (hdf : deriv f e = (c : ℂ)) (hc : c < 0)
    (hstar : ∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z)) :
    ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → (f z).im < 0 := by
  filter_upwards [imaginary_coordinate_estimate hf hdf hc.ne hstar] with z hz
  intro hzim
  rw [abs_of_neg hc, abs_of_pos hzim] at hz
  have hupp := (abs_le.mp hz).2
  nlinarith [mul_neg_of_neg_of_pos hc hzim]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
