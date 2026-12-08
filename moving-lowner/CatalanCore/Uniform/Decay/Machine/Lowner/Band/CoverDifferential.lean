module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Identity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Differential

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

noncomputable def criticalPolynomial (d : Data) : Polynomial ℝ :=
  2*d.E*d.N.derivative-d.N*d.E.derivative

theorem zPrime_real_ne_zero {η j : ℝ} (hη : 0 < η) : zPrime η (j : ℂ) ≠ 0 := by
  have he : zPrime η (j : ℂ) = ((η/2*(1+(j⁻¹)^2) : ℝ) : ℂ) := by
    simp [zPrime]
  rw [he]
  apply Complex.ofReal_ne_zero.mpr
  have hs : 0 < 1+(j⁻¹)^2 := by nlinarith [sq_nonneg (j⁻¹)]
  exact ne_of_gt (mul_pos (half_pos hη) hs)

theorem cover_phase_differential (d : Data) (h : d.Admissible) {Θ θ : ℂ → ℂ}
    {j : ℝ} (hj : j ≠ 0) (hθ : AnalyticAt ℂ θ (j : ℂ))
    (heθ : θ =ᶠ[𝓝[upper] (j : ℂ)] Θ)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r) :
    2*CoverAux.eval d.E (d.z j)*d.yExtension (d.realProjection j) j*deriv θ (j : ℂ) =
      CoverAux.eval (criticalPolynomial d) (d.z j)*zPrime d.η j := by
  let J := d.realProjection j
  let π : ℂ → ℂ := fun w => d.piExtension J (d.z w)
  have hπa : AnalyticAt ℂ π (j : ℂ) := by
    have hpa : AnalyticAt ℂ (d.piExtension J) (d.z (j : ℂ)) := by
      simpa only [Data.z_ofReal] using d.piExtension_analyticAt J h1 he
    exact hpa.comp (projection_analytic_real d hj)
  have hπ₀ : π j ≠ 0 := by
    simpa only [π,Data.z_ofReal] using d.piExtension_ne_zero J hp h1 he
  have hprod : (fun w => Complex.exp (θ w)*π w) =ᶠ[𝓝 (j : ℂ)]
      (fun w => CoverAux.eval d.N (d.z w)+d.yExtension J w) := by
    filter_upwards [boundary_exponential_germ d h hj hθ heθ hexp hp h1 he hr,
      hπa.continuousAt.eventually_ne hπ₀] with w hw hn
    change Complex.exp (θ w)*d.piExtension J (d.z w) = _
    rw [hw]
    exact div_mul_cancel₀ _ hn
  have hsq : (fun w => d.yExtension J w^2) =ᶠ[𝓝 (j : ℂ)]
      (fun w => CoverAux.eval d.N (d.z w)^2-π w^2) := by
    have hn : (j : ℂ) ≠ 0 := by exact_mod_cast hj
    filter_upwards [eventually_ne_nhds hn] with w hw
    exact yExtension_square d h J hw
  have hπsq : (fun w => π w^2) =ᶠ[𝓝 (j : ℂ)] (fun w => CoverAux.eval d.E (d.z w)) :=
    Filter.Eventually.of_forall (fun w => piExtension_square d J (d.z w))
  have hh := phase_differential_numerator hθ.differentiableAt.hasDerivAt
    hπa.differentiableAt.hasDerivAt (polynomial_cover_hasDerivAt d d.N hj)
    (yExtension_analytic_real d hj hr).differentiableAt.hasDerivAt
    (polynomial_cover_hasDerivAt d d.E hj) hπ₀ hprod hsq hπsq
  change 2*CoverAux.eval d.E (d.z j)*d.yExtension J j*deriv θ (j : ℂ) = _ at hh
  rw [hh]
  simp only [criticalPolynomial,CoverAux.eval_sub,CoverAux.eval_mul,CoverAux.eval_C]
  have htwo : CoverAux.eval (2 : Polynomial ℝ) (d.z j) = (2 : ℂ) := by
    change CoverAux.eval (Polynomial.C (2 : ℝ)) (d.z j) = (2 : ℂ)
    rw [CoverAux.eval_C]
    norm_num
  rw [htwo]
  ring

theorem cover_phase_stationary (d : Data) (h : d.Admissible) {Θ θ : ℂ → ℂ}
    {j : ℝ} (hj : j ≠ 0) (hθ : AnalyticAt ℂ θ (j : ℂ))
    (heθ : θ =ᶠ[𝓝[upper] (j : ℂ)] Θ)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r) (hd : deriv θ (j : ℂ) = 0) :
    (criticalPolynomial d).eval (d.realProjection j) = 0 := by
  have hh := cover_phase_differential d h hj hθ heθ hexp hp h1 he hr
  rw [hd,mul_zero,Data.z_ofReal,eval_real] at hh
  have hz := (mul_eq_zero.mp hh.symm).resolve_right (zPrime_real_ne_zero h.η_pos)
  exact_mod_cast hz

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
