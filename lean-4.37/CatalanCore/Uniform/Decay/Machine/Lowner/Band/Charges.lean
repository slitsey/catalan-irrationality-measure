module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.LogPrimitive
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Identity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Values

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem charged_boundary_limit (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r) :
    ∃ v : ℂ, Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 v) := by
  let J := d.realProjection j
  let F : ℂ → ℂ := fun w =>
    (CoverAux.eval d.N (d.z w)+d.yExtension J w)^2/CoverAux.eval d.E (d.z w)
  have hn : AnalyticAt ℂ (fun w => CoverAux.eval d.N (d.z w)) (j : ℂ) :=
    ((Polynomial.differentiable (d.N.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))).comp
      (projection_analytic_real d hj)
  have hE : AnalyticAt ℂ (fun w => CoverAux.eval d.E (d.z w)) (j : ℂ) :=
    ((Polynomial.differentiable (d.E.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))).comp
      (projection_analytic_real d hj)
  have hF : MeromorphicAt F (j : ℂ) :=
    ((hn.add (yExtension_analytic_real d hj hr)).pow 2).meromorphicAt.div hE.meromorphicAt
  have heF : ∀ᶠ w in 𝓝[upper] (j : ℂ), Complex.exp (2*Θ w) = F w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have he2 : Complex.exp (2*Θ w) = Complex.exp (Θ w)^2 := by
      simpa only [Nat.cast_ofNat] using Complex.exp_natCast_mul 2 (Θ w)
    rw [he2,hexp w hw,← d.phaseExpExtension_eq h.η_pos J hw]
    change ((CoverAux.eval d.N (d.z w)+d.yExtension J w)/d.piExtension J (d.z w))^2 = _
    rw [div_pow,piExtension_square]
  obtain ⟨k,K,hK,heK⟩ := meromorphic_phase_logarithmic j hΘ hF heF
  apply logarithmic_primitive_limit d hj hW (K := fun w => K w/2)
    (hK.continuousAt.div_const 2) hder ((k : ℂ)/2)
  filter_upwards [heK] with w hw
  linear_combination hw/2

/-- The only real radical endpoints are disjoint from the charged denominator.
This is a finite algebraic check on the named endpoint list. -/
def EndpointsUncharged (d : Data) : Prop := ∀ r ∈ d.roots,
  CoverAux.eval d.P (r : ℂ) ≠ 0 ∧ r ≠ 1 ∧ r ≠ d.e

theorem all_finite_boundary_limits (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w) :
    ∀ j : ℝ, j ≠ 0 → ∃ v : ℂ, Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 v) := by
  intro j hj
  by_cases hr : ∀ r ∈ d.roots, d.realProjection j ≠ r
  · exact charged_boundary_limit d h hΘ hW hexp hder hj hr
  · push_neg at hr
    obtain ⟨r,hr,heq⟩ := hr
    have huc := hu r hr
    obtain ⟨θ,v,hθ,heθ,heθexp,hv⟩ := uncharged_boundary_limits d h hΘ.continuousOn hW hexp hder
      hj (by simpa only [heq] using huc.1) (by simpa only [heq] using huc.2.1)
      (by simpa only [heq] using huc.2.2)
    exact ⟨v,hv⟩

theorem finite_boundaryTrace_continuous (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w) :
    ContinuousOn (boundaryTrace W) ({0}ᶜ : Set ℝ) := by
  apply boundaryTrace_continuousOn
  intro j hj
  exact all_finite_boundary_limits d h hu hΘ hW hexp hder j hj

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
