module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PhaseSquare
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Branch
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Orientation

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set

/-- A reflected positive analytic coefficient gives the principal square coordinate in the upper half-plane. -/
theorem real_axis_coordinate {H : ℂ → ℂ} {e a : ℝ}
    (hH : AnalyticAt ℂ H (e : ℂ)) (ha : 0 < a) (haxis : H e = (a : ℂ))
    (hstar : ∀ᶠ z in 𝓝 (e : ℂ), H (star z) / H e = star (H z / H e)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
        0 < (f z).im ∧ 4 * f z ^ (1 / 2 : ℂ) = (z - e) ^ (1 / 2 : ℂ) * H z := by
  let q : ℂ → ℂ := fun z => H z / 4
  let f : ℂ → ℂ := fun z => (z - e) * q z ^ 2
  have hq : AnalyticAt ℂ q (e : ℂ) := hH.div_const
  have hf : AnalyticAt ℂ f (e : ℂ) := (analyticAt_id.sub analyticAt_const).mul (hq.pow 2)
  have hf0 : f e = 0 := by simp [f]
  have hdf : deriv f e = (((a / 4) ^ 2 : ℝ) : ℂ) := by
    have hd := ((hasDerivAt_id (e : ℂ)).sub_const (e : ℂ)).mul (hq.differentiableAt.hasDerivAt.pow 2)
    have hfun : f = (fun x : ℂ => id x - (e : ℂ)) * q ^ 2 := by funext z; rfl
    rw [hfun]
    convert hd.deriv using 1 <;> simp [q, haxis]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hHstar : ∀ᶠ z in 𝓝 (e : ℂ), H (star z) = star (H z) := by
    filter_upwards [hstar] with z hz
    have hz' : H (star z) / (a : ℂ) = star (H z) / (a : ℂ) := by simpa [haxis, map_div] using hz
    exact (div_left_inj' ha0).mp hz'
  have hfs : ∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z) := by
    filter_upwards [hHstar] with z hz
    simp only [Complex.star_def] at hz
    simp [f, q, Complex.star_def, hz]
  have hapos : 0 < (a / 4) ^ 2 := sq_pos_of_pos (by positivity)
  have hside := SimpleEnd.coordinate_upper_orientation hf hdf hapos hfs
  have hqre : ∀ᶠ z in 𝓝 (e : ℂ), 0 < (q z).re := by
    have ht := (Complex.continuous_re.continuousAt.comp hq.continuousAt).tendsto
    apply ht.eventually (lt_mem_nhds ?_)
    simp [q, haxis]
    positivity
  have hq2re : ∀ᶠ z in 𝓝 (e : ℂ), 0 < (q z ^ 2).re := by
    have ht := (Complex.continuous_re.continuousAt.comp (hq.pow 2).continuousAt).tendsto
    apply ht.eventually (lt_mem_nhds ?_)
    norm_num [q, haxis, pow_two, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
    nlinarith [sq_pos_of_pos ha]
  refine ⟨f, hf, hf0, ?_, ?_⟩
  · rw [hdf]
    exact Complex.ofReal_ne_zero.mpr hapos.ne'
  · filter_upwards [hside, hqre, hq2re] with z hz hqr hq2r
    intro him
    refine ⟨hz him, ?_⟩
    have hw : 0 < (z - (e : ℂ)).im := by simpa using him
    have hsplit := SimpleEnd.cpow_mul_same_half_plane hq2r (Or.inl ⟨hw, hz him⟩) (1 / 2 : ℂ)
    have hsquare : (q z ^ 2) ^ (1 / 2 : ℂ) = q z := by
      simpa only [one_div] using Complex.sq_cpow_two_inv hqr
    change 4 * ((z - e) * q z ^ 2) ^ (1 / 2 : ℂ) = _
    rw [hsplit, hsquare]
    dsimp [q]
    ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


