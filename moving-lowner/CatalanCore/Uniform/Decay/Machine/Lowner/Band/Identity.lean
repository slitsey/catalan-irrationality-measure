module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Trace
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem analytic_upper_germ_eq {f g : ℂ → ℂ} {j : ℝ}
    (hf : AnalyticAt ℂ f (j : ℂ)) (hg : AnalyticAt ℂ g (j : ℂ))
    (he : f =ᶠ[𝓝[upper] (j : ℂ)] g) : f =ᶠ[𝓝 (j : ℂ)] g := by
  haveI : NeBot (𝓝[upper] (j : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (real_mem_closure_upper j)
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  apply he.frequently.filter_mono
  apply nhdsWithin_mono
  intro w hw
  change w ≠ (j : ℂ)
  intro hew
  rw [hew] at hw
  simpa [upper] using hw

theorem boundary_exponential_germ (d : Data) (h : d.Admissible) {Θ θ : ℂ → ℂ}
    {j : ℝ} (hj : j ≠ 0) (hθ : AnalyticAt ℂ θ (j : ℂ))
    (heθ : θ =ᶠ[𝓝[upper] (j : ℂ)] Θ)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r) :
    (fun w => Complex.exp (θ w)) =ᶠ[𝓝 (j : ℂ)] d.phaseExpExtension (d.realProjection j) := by
  apply analytic_upper_germ_eq hθ.cexp'
    (phaseExpExtension_analytic_real d hj hp h1 he hr)
  filter_upwards [heθ,self_mem_nhdsWithin] with w hw hwu
  change Complex.exp (θ w) = d.phaseExpExtension (d.realProjection j) w
  rw [hw,hexp w hwu,d.phaseExpExtension_eq h.η_pos _ hwu]

theorem projection_hasDerivAt_real (d : Data) {j : ℝ} (hj : j ≠ 0) :
    HasDerivAt d.z (zPrime d.η j) (j : ℂ) := by
  have hn : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  have hh := (((hasDerivAt_id (j : ℂ)).sub ((hasDerivAt_id (j : ℂ)).inv hn)).const_mul
    ((d.η/2 : ℝ) : ℂ)).const_add (d.ξ : ℂ)
  change HasDerivAt (fun w : ℂ => (d.ξ : ℂ)+((d.η/2 : ℝ) : ℂ)*(w-w⁻¹)) _ _
  convert hh using 1 <;> simp [zPrime,Pi.sub_apply,Pi.inv_apply,div_eq_mul_inv,inv_pow]

theorem polynomial_cover_hasDerivAt (d : Data) (p : Polynomial ℝ) {j : ℝ} (hj : j ≠ 0) :
    HasDerivAt (fun w => CoverAux.eval p (d.z w))
      (CoverAux.eval p.derivative (d.z j)*zPrime d.η j) (j : ℂ) := by
  have hh := ((p.map (algebraMap ℝ ℂ)).hasDerivAt (d.z (j : ℂ))).comp
    (j : ℂ) (projection_hasDerivAt_real d hj)
  simpa only [CoverAux.eval,Polynomial.derivative_map,Function.comp_def] using hh

theorem yExtension_analytic_real (d : Data) {j : ℝ} (hj : j ≠ 0)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r) :
    AnalyticAt ℂ (d.yExtension (d.realProjection j)) (j : ℂ) := by
  have hz := projection_analytic_real d hj
  have hH := (Polynomial.differentiable (d.H.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))
  have hroots : AnalyticAt ℂ (d.rootsExtension (d.realProjection j)) (d.z (j : ℂ)) := by
    simpa only [Data.z_ofReal] using d.rootsExtension_analyticAt (d.realProjection j) hr
  exact ((analyticAt_const.mul (hH.comp hz)).mul (tipRoot_analytic_real d.η hj)).mul
    (hroots.comp hz)

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
