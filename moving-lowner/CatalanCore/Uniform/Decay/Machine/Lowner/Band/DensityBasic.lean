module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Certificate

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

noncomputable def rawDensity (d : Data) (Θ : ℂ → ℂ) (a b x : ℝ) : ℝ :=
  a+b*(rawPhase d Θ x).im

theorem regular_phase_extension (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r) :
    ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ (j : ℂ) ∧ θ =ᶠ[𝓝[upper] (j : ℂ)] Θ := by
  apply extend_log_across_real j hΘ (phaseExpExtension_analytic_real d hj hp h1 he hr)
    (phaseExpExtension_nonzero d h hj hp h1 he)
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (hexp w hw).trans (d.phaseExpExtension_eq h.η_pos _ hw).symm

theorem phase_im_hasDerivAt {θ : ℂ → ℂ} {j : ℝ} {t : ℂ} (ht : HasDerivAt θ t (j : ℂ)) :
    HasDerivAt (fun x : ℝ => (θ x).im) t.im j := by
  have hh := (ht.mul_const (-I)).real_of_complex
  simpa only [mul_re,neg_re,I_re,neg_zero,mul_zero,neg_im,I_im,mul_neg_one,zero_sub,neg_neg] using hh

theorem rawDensity_hasDerivAt_of_extension (d : Data) (hη : 0 < d.η) {Θ θ : ℂ → ℂ}
    {x a b : ℝ} (hθ : AnalyticAt ℂ θ (rawLift d x : ℂ))
    (heθ : θ =ᶠ[𝓝[upper] (rawLift d x : ℂ)] Θ) :
    HasDerivAt (rawDensity d Θ a b)
      (b*(deriv θ (rawLift d x : ℂ)).im*(rawLift d x/Primitive.R d.ξ d.η x)) x := by
  have hh := ((phase_im_hasDerivAt hθ.differentiableAt.hasDerivAt).const_mul b).const_add a
  have hd := hh.comp x (Primitive.w_hasDerivAt d.ξ d.η x hη)
  change HasDerivAt (fun u : ℝ => a+b*(θ (rawLift d u)).im)
    (b*(deriv θ (rawLift d x : ℂ)).im*(rawLift d x/Primitive.R d.ξ d.η x)) x at hd
  apply hd.congr_of_eventuallyEq
  have ht : Tendsto (rawLift d) (𝓝 x) (𝓝 (rawLift d x)) :=
    (Primitive.w_continuous d.ξ d.η).continuousAt.tendsto
  filter_upwards [ht.eventually (boundaryTrace_eq_analytic_germ hθ heθ)] with u hu
  change a+b*(boundaryTrace Θ (rawLift d u)).im = a+b*(θ (rawLift d u)).im
  rw [hu]

theorem rawDensity_stationary_root (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {x a b : ℝ} (hΔ : d.N.eval x^2-d.E.eval x < 0) (hb : b ≠ 0)
    (hd : deriv (rawDensity d Θ a b) x = 0) : (criticalPolynomial d).eval x = 0 := by
  have hE : 0 < d.E.eval x := by nlinarith [sq_nonneg (d.N.eval x)]
  obtain ⟨hp,h1,he⟩ := positive_E_denominator_regular d hE
  have hr := negative_discriminant_avoids_roots d h hΔ
  let j := rawLift d x
  have hj : j ≠ 0 := ne_of_gt (rawLift_pos d h.η_pos x)
  have hjx : d.realProjection j = x := rawLift_projection d h.η_pos x
  obtain ⟨θ,hθ,heθ⟩ := regular_phase_extension d h hΘ hexp hj
    (by simpa only [hjx] using hp) (by simpa only [hjx] using h1)
    (by simpa only [hjx] using he) (by simpa only [hjx] using hr)
  have hder := rawDensity_hasDerivAt_of_extension d h.η_pos hθ heθ (a := a) (b := b)
  have hprod := hder.deriv.symm.trans hd
  have hrate : j/Primitive.R d.ξ d.η x ≠ 0 :=
    div_ne_zero hj (ne_of_gt (Primitive.R_positive d.ξ d.η x h.η_pos))
  change b*(deriv θ (j : ℂ)).im*(j/Primitive.R d.ξ d.η x) = 0 at hprod
  have him := (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hrate)).resolve_left hb
  have hdw : deriv (fun u : ℝ => a+b*(θ u).im) j = 0 := by
    rw [(((phase_im_hasDerivAt hθ.differentiableAt.hasDerivAt).const_mul b).const_add a).deriv,him,mul_zero]
  have hk := density_stationary_root d h hj hθ heθ hexp
    (by simpa only [hjx] using hp) (by simpa only [hjx] using h1)
    (by simpa only [hjx] using he) (by simpa only [hjx] using hr)
    (by simpa only [hjx] using hE) (by simpa only [hjx] using hΔ) hb hdw
  simpa only [hjx] using hk

theorem rawDensity_hasDerivAt_zero_of_numerator_zero (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hk : criticalPolynomial d = 0) {x a b : ℝ} (hΔ : d.N.eval x^2-d.E.eval x < 0) :
    HasDerivAt (rawDensity d Θ a b) 0 x := by
  have hE : 0 < d.E.eval x := by nlinarith [sq_nonneg (d.N.eval x)]
  obtain ⟨hp,h1,he⟩ := positive_E_denominator_regular d hE
  have hr := negative_discriminant_avoids_roots d h hΔ
  let j := rawLift d x
  have hj : j ≠ 0 := ne_of_gt (rawLift_pos d h.η_pos x)
  have hjx : d.realProjection j = x := rawLift_projection d h.η_pos x
  obtain ⟨θ,hθ,heθ⟩ := regular_phase_extension d h hΘ hexp hj
    (by simpa only [hjx] using hp) (by simpa only [hjx] using h1)
    (by simpa only [hjx] using he) (by simpa only [hjx] using hr)
  have hf := cover_phase_differential d h hj hθ heθ hexp
    (by simpa only [hjx] using hp) (by simpa only [hjx] using h1)
    (by simpa only [hjx] using he) (by simpa only [hjx] using hr)
  rw [hk] at hf
  simp only [CoverAux.eval,Polynomial.map_zero,Polynomial.eval_zero,zero_mul] at hf
  have hy := (boundary_squares d h hj).2
  rw [hjx] at hy
  have hyi := (imaginary_radical hy hΔ).2
  have hy₀ : d.yExtension (d.realProjection j) (j : ℂ) ≠ 0 := by
    intro hz
    rw [hjx] at hz
    exact hyi (by rw [hz]; rfl)
  have hEc : CoverAux.eval d.E (d.z (j : ℂ)) ≠ 0 := by
    rw [Data.z_ofReal,hjx,eval_real]
    exact_mod_cast ne_of_gt hE
  have htd : deriv θ (j : ℂ) = 0 := (mul_eq_zero.mp hf).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hEc) hy₀)
  have hd := rawDensity_hasDerivAt_of_extension d h.η_pos hθ heθ (a := a) (b := b)
  change deriv θ (rawLift d x : ℂ) = 0 at htd
  simpa only [htd,Complex.zero_im,mul_zero,zero_mul] using hd

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
