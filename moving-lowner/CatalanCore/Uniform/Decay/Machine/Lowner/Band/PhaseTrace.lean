module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Values
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Stationary

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem phaseTrace_continuous (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) :
    ContinuousOn (boundaryTrace Θ) (unchargedBoundary d) := by
  apply boundaryTrace_continuousOn
  intro j hj
  obtain ⟨θ,hθ,heθ,hexθ⟩ := continuous_phase_extension d h hΘ hexp hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
  exact ⟨θ j,(hθ.tendsto.mono_left nhdsWithin_le_nhds).congr' heθ⟩

theorem phaseTrace_exponential (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {j : ℝ} (hj : j ∈ unchargedBoundary d) :
    Complex.exp (boundaryTrace Θ j) = d.phaseExpExtension (d.realProjection j) j := by
  obtain ⟨θ,hθ,heθ,hexθ⟩ := continuous_phase_extension d h hΘ hexp hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
  have hv := extendFrom_eq (real_mem_closure_upper j)
    ((hθ.tendsto.mono_left nhdsWithin_le_nhds).congr' heθ)
  change boundaryTrace Θ j = θ j at hv
  rw [hv]
  exact hexθ

theorem trace_derivative_regular (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r) :
    deriv (realTrace W) j = (boundaryTrace Θ j).re*(d.η/2*(1+(j⁻¹)^2)) := by
  obtain ⟨θ,v,hθ,hv,heθ,hev⟩ := regular_boundary_extension d h hΘ hW hexp hder hj hp h1 he hr
  have heval := (boundaryTrace_eq_analytic_germ hθ heθ).eq_of_nhds
  rw [heval]
  exact realTrace_derivative hv hθ hj hev heθ hder

theorem realProjection_continuousAt (d : Data) {j : ℝ} (hj : j ≠ 0) :
    ContinuousAt d.realProjection j := by
  exact continuousAt_const.add (continuousAt_const.mul
    (continuousAt_id.sub (continuousAt_id.inv₀ hj)))

/-- The zero real part on a band is derived locally from the cover; it is not
an interval hypothesis in the stationary-density theorem. -/
theorem continued_phase_band_real_germ (d : Data) (h : d.Admissible) {Θ θ : ℂ → ℂ}
    {j : ℝ} (hj : j ≠ 0) (hθ : AnalyticAt ℂ θ (j : ℂ))
    (heθ : θ =ᶠ[𝓝[upper] (j : ℂ)] Θ)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r)
    (hE : 0 < d.E.eval (d.realProjection j))
    (hΔ : d.N.eval (d.realProjection j)^2-d.E.eval (d.realProjection j) < 0) :
    ∀ᶠ x : ℝ in 𝓝 j, (θ x).re = 0 := by
  let J := d.realProjection j
  have hreal := Complex.continuous_ofReal.continuousAt.tendsto.eventually
    (boundary_exponential_germ d h hj hθ heθ hexp hp h1 he hr)
  have hEc : ContinuousAt (fun x => d.E.eval (d.realProjection x)) j :=
    d.E.continuous.continuousAt.comp (realProjection_continuousAt d hj)
  have hNc : ContinuousAt (fun x => d.N.eval (d.realProjection x)) j :=
    d.N.continuous.continuousAt.comp (realProjection_continuousAt d hj)
  have hEp := hEc.eventually (Ioi_mem_nhds hE)
  have hΔp := (hNc.pow 2 |>.sub hEc).eventually (Iio_mem_nhds hΔ)
  filter_upwards [hreal,hEp,hΔp,eventually_ne_nhds hj] with x hx hEx hΔx hx₀
  have hπsq : d.piExtension J (d.z (x : ℂ))^2 = ((d.E.eval (d.realProjection x) : ℝ) : ℂ) := by
    rw [piExtension_square,Data.z_ofReal,eval_real]
  have hysq := yExtension_square d h J (w := (x : ℂ)) (by exact_mod_cast hx₀)
  rw [hπsq,Data.z_ofReal,eval_real] at hysq
  have hy : d.yExtension J (x : ℂ)^2 =
      ((d.N.eval (d.realProjection x)^2-d.E.eval (d.realProjection x) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_pow] using hysq
  apply (real_denominator_band hπsq hEx hy hΔx ?_).1
  simpa only [Data.phaseExpExtension,Data.z_ofReal,eval_real] using hx

theorem density_stationary_root (d : Data) (h : d.Admissible) {Θ θ : ℂ → ℂ}
    {j a b : ℝ} (hj : j ≠ 0) (hθ : AnalyticAt ℂ θ (j : ℂ))
    (heθ : θ =ᶠ[𝓝[upper] (j : ℂ)] Θ)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r)
    (hE : 0 < d.E.eval (d.realProjection j))
    (hΔ : d.N.eval (d.realProjection j)^2-d.E.eval (d.realProjection j) < 0)
    (hb : b ≠ 0) (hd : deriv (fun x : ℝ => a+b*(θ x).im) j = 0) :
    (criticalPolynomial d).eval (d.realProjection j) = 0 := by
  exact band_density_stationary_polynomial d h hj hθ heθ hexp hp h1 he hr
    (continued_phase_band_real_germ d h hj hθ heθ hexp hp h1 he hr hE hΔ) hb hd

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
