module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.DerivativeOrientation

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology

theorem real_coordinate_sign {f : ℂ → ℂ} {e c : ℝ}
    (hf : AnalyticAt ℂ f (e : ℂ)) (hfe : f e = 0) (hdf : deriv f e = (c : ℂ)) (hc : c ≠ 0)
    (hstar : ∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z)) :
    ∀ᶠ x : ℝ in 𝓝 e, (f x).im = 0 ∧ (x ≠ e →
      (0 < (f x).re ↔ 0 < c*(x-e)) ∧ ((f x).re < 0 ↔ c*(x-e) < 0)) := by
  have hd : HasDerivAt f (c : ℂ) (e : ℂ) := by rw [← hdf]; exact hf.differentiableAt.hasDerivAt
  have hb := hd.hasFDerivAt.isLittleO.bound (half_pos (abs_pos.mpr hc))
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 e) (𝓝 (e : ℂ)) :=
    Complex.continuous_ofReal.tendsto e
  filter_upwards [ht.eventually hb, ht.eventually hstar] with x hxb hxs
  have hfstar : f x = star (f x) := by simpa using hxs
  have him : (f x).im = 0 := by
    have hh := congrArg Complex.im hfstar
    simp only [Complex.star_def, Complex.conj_im] at hh
    linarith
  refine ⟨him, ?_⟩
  intro hxe
  have hbound : ‖f x - ((x : ℂ)-e)*(c : ℂ)‖ ≤ |c|/2*|x-e| := by
    simpa only [hfe, sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hxb
  have herr : |(f x).re-(x-e)*c| ≤ |c*(x-e)|/2 := by
    have hh := (Complex.abs_re_le_norm (f x - ((x : ℂ)-e)*(c : ℂ))).trans hbound
    have he : |c|/2*|x-e| = |c*(x-e)|/2 := by rw [abs_mul]; ring
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_sub, mul_zero, sub_zero, he] using hh
  have hs0 : c*(x-e) ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr hxe)
  rcases lt_or_gt_of_ne hs0 with hn | hp
  · rw [abs_of_neg hn] at herr
    have hneg : (f x).re < 0 := by have hh := (abs_le.mp herr).2; linarith
    exact ⟨iff_of_false (not_lt.mpr hneg.le) (not_lt.mpr hn.le), iff_of_true hneg hn⟩
  · rw [abs_of_pos hp] at herr
    have hpos : 0 < (f x).re := by have hh := (abs_le.mp herr).1; linarith
    exact ⟨iff_of_true hpos hp, iff_of_false (not_lt.mpr hpos.le) (not_lt.mpr hp.le)⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
