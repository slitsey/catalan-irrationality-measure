module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.CoverDifferential
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

/-- Real differentiation of an analytic phase on a band recovers both components
of its complex derivative. The affine form includes either physical sheet. -/
theorem derivative_zero_of_band_density_stationary {θ : ℂ → ℂ} {j a b : ℝ}
    (hθ : AnalyticAt ℂ θ (j : ℂ))
    (hr : ∀ᶠ x : ℝ in 𝓝 j, (θ x).re = 0) (hb : b ≠ 0)
    (hd : deriv (fun x : ℝ => a+b*(θ x).im) j = 0) : deriv θ (j : ℂ) = 0 := by
  have hθd := hθ.differentiableAt.hasDerivAt
  have him : HasDerivAt (fun x : ℝ => (θ x).im) (deriv θ (j : ℂ)).im j := by
    have hh := (hθd.mul_const (-I)).real_of_complex
    simpa only [mul_re,neg_re,I_re,neg_zero,mul_zero,neg_im,I_im,mul_neg_one,
      zero_sub,neg_neg] using hh
  have hrd : deriv (fun x : ℝ => (θ x).re) j = 0 := by
    have heq : (fun x : ℝ => (θ x).re) =ᶠ[𝓝 j] (fun _ => (0 : ℝ)) := hr
    rw [heq.deriv_eq,deriv_const]
  have hre : (deriv θ (j : ℂ)).re = 0 := hθd.real_of_complex.deriv.symm.trans hrd
  have hdd := ((him.const_mul b).const_add a).deriv
  have hprod : b*(deriv θ (j : ℂ)).im = 0 := hdd.symm.trans hd
  have him0 := (mul_eq_zero.mp hprod).resolve_left hb
  exact Complex.ext hre him0

theorem band_density_stationary_polynomial (d : Data) (h : d.Admissible) {Θ θ : ℂ → ℂ}
    {j a b : ℝ} (hj : j ≠ 0) (hθ : AnalyticAt ℂ θ (j : ℂ))
    (heθ : θ =ᶠ[𝓝[upper] (j : ℂ)] Θ)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r)
    (hreal : ∀ᶠ x : ℝ in 𝓝 j, (θ x).re = 0) (hb : b ≠ 0)
    (hd : deriv (fun x : ℝ => a+b*(θ x).im) j = 0) :
    (criticalPolynomial d).eval (d.realProjection j) = 0 := by
  exact cover_phase_stationary d h hj hθ heθ hexp hp h1 he hr
    (derivative_zero_of_band_density_stationary hθ hreal hb hd)

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
