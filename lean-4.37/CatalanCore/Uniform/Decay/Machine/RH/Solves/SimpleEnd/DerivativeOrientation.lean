module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Orientation

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology

theorem reflected_derivative_real {f : ℂ → ℂ} {e : ℝ}
    (hf : AnalyticAt ℂ f (e : ℂ))
    (hstar : ∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z)) : (deriv f e).im = 0 := by
  have hd : HasDerivAt (fun z : ℂ => star (f (star z))) (star (deriv f e)) (e : ℂ) := by
    simpa only [Function.comp_def, Complex.star_def, Complex.conj_ofReal] using
      hf.differentiableAt.hasDerivAt.star_conj
  have he : (fun z : ℂ => star (f (star z))) =ᶠ[𝓝 (e : ℂ)] f := by
    filter_upwards [hstar] with z hz
    rw [hz, star_star]
  have hi : star (deriv f e) = deriv f e := hd.deriv.symm.trans he.deriv_eq
  have him := congrArg Complex.im hi
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem no_opposite_upper_sign {f : ℂ → ℂ} {e : ℝ}
    (hp : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → 0 < (f z).im)
    (hn : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → (f z).im < 0) : False := by
  have hc : Continuous (fun t : ℝ => (e : ℂ) + (t : ℂ) * I) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (e : ℂ) + (t : ℂ) * I) (𝓝[>] 0) (𝓝 (e : ℂ)) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, False := by
    filter_upwards [ht.eventually hp, ht.eventually hn, self_mem_nhdsWithin] with t htp htn htpos
    have hi : 0 < ((e : ℂ) + (t : ℂ) * I).im := by simpa using htpos
    exact (not_lt_of_gt (htp hi)) (htn hi)
  obtain ⟨_, hfalse⟩ := hh.exists
  exact hfalse

theorem oriented_derivative_sign {f : ℂ → ℂ} {e : ℝ} (right : Bool)
    (hf : AnalyticAt ℂ f (e : ℂ)) (hdf : deriv f e ≠ 0)
    (hstar : ∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z))
    (hside : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
      if right then (f z).im < 0 else 0 < (f z).im) :
    ∃ c : ℝ, deriv f e = (c : ℂ) ∧ (if right then c < 0 else 0 < c) := by
  have hdreal : deriv f e = ((deriv f e).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using reflected_derivative_real hf hstar
  have hc0 : (deriv f e).re ≠ 0 := by intro h; apply hdf; rw [hdreal, h]; simp
  refine ⟨(deriv f e).re, hdreal, ?_⟩
  cases right
  · by_contra h
    have hc : (deriv f e).re < 0 := lt_of_le_of_ne (le_of_not_gt h) hc0
    exact no_opposite_upper_sign hside (coordinate_lower_orientation hf hdreal hc hstar)
  · by_contra h
    have hc : 0 < (deriv f e).re := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hc0)
    exact no_opposite_upper_sign (coordinate_upper_orientation hf hdreal hc hstar) hside

theorem reflected_nonreal_image {f : ℂ → ℂ} {e : ℝ} (right : Bool)
    (hstar : ∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z))
    (hside : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
      if right then (f z).im < 0 else 0 < (f z).im) :
    ∀ᶠ z in 𝓝 (e : ℂ), z.im ≠ 0 → f z ∈ Complex.slitPlane := by
  have hu : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → (f z).im ≠ 0 := by
    filter_upwards [hside] with z hz
    intro him
    cases right
    · exact ne_of_gt (hz him)
    · exact ne_of_lt (hz him)
  have ht : Tendsto (fun z : ℂ => star z) (𝓝 (e : ℂ)) (𝓝 (e : ℂ)) := by
    have hc : ContinuousAt (fun z : ℂ => star z) (e : ℂ) := continuous_star.continuousAt
    simpa using hc.tendsto
  filter_upwards [hu, ht.eventually hu, hstar] with z hzu hzsu hzs
  intro him
  apply Or.inr
  rcases lt_or_gt_of_ne him with hn | hp
  · have hi : 0 < (star z).im := by simpa using neg_pos.mpr hn
    have hfi := hzsu hi
    rw [hzs] at hfi
    simpa using hfi
  · exact hzu hp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
