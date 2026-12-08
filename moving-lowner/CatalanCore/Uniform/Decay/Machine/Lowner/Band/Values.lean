module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.RadicalContinuity
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

noncomputable def boundaryTrace (W : ℂ → ℂ) (j : ℝ) : ℂ := extendFrom upper W (j : ℂ)

noncomputable def realTrace (W : ℂ → ℂ) (j : ℝ) : ℝ := (boundaryTrace W j).re

theorem boundaryTrace_continuousOn {W : ℂ → ℂ} {s : Set ℝ}
    (hl : ∀ j ∈ s, ∃ v, Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 v)) :
    ContinuousOn (boundaryTrace W) s := by
  have hc : ContinuousOn (extendFrom upper W) (((↑) : ℝ → ℂ) '' s) := by
    apply continuousOn_extendFrom
    · rintro _ ⟨j,hj,rfl⟩
      exact real_mem_closure_upper j
    · rintro _ ⟨j,hj,rfl⟩
      exact hl j hj
  exact hc.comp Complex.continuous_ofReal.continuousOn (fun j hj => ⟨j,hj,rfl⟩)

theorem boundaryTrace_eq_analytic_germ {W v : ℂ → ℂ} {j : ℝ}
    (hv : AnalyticAt ℂ v (j : ℂ)) (hev : v =ᶠ[𝓝[upper] (j : ℂ)] W) :
    boundaryTrace W =ᶠ[𝓝 j] (fun r : ℝ => v r) := by
  have hh : ∀ᶠ z in 𝓝 (j : ℂ), v =ᶠ[𝓝[upper] z] W :=
    eventually_nhds_nhdsWithin.mpr hev
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.eventually
    (hh.and hv.eventually_analyticAt)
  filter_upwards [hr] with r hr
  exact extendFrom_eq (real_mem_closure_upper r)
    ((hr.2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hr.1)

theorem realTrace_hasDerivAt {W v : ℂ → ℂ} {j : ℝ}
    (hv : AnalyticAt ℂ v (j : ℂ)) (hev : v =ᶠ[𝓝[upper] (j : ℂ)] W) :
    HasDerivAt (realTrace W) (deriv v (j : ℂ)).re j := by
  apply hv.differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq
  filter_upwards [boundaryTrace_eq_analytic_germ hv hev] with r hr
  change (boundaryTrace W r).re = (v r).re
  rw [hr]

theorem realTrace_derivative {v θ W Θ : ℂ → ℂ} {j η : ℝ}
    (hv : AnalyticAt ℂ v (j : ℂ)) (hθ : AnalyticAt ℂ θ (j : ℂ)) (hj : j ≠ 0)
    (hev : v =ᶠ[𝓝[upper] (j : ℂ)] W) (heθ : θ =ᶠ[𝓝[upper] (j : ℂ)] Θ)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime η w) :
    deriv (realTrace W) j = (θ j).re*(η/2*(1+(j⁻¹)^2)) := by
  rw [(realTrace_hasDerivAt hv hev).deriv,boundary_derivative hv hθ hj hev heθ hder]
  have he : zPrime η (j : ℂ) = ((η/2*(1+(j⁻¹)^2) : ℝ) : ℂ) := by simp [zPrime]
  rw [he]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

noncomputable def unchargedBoundary (d : Data) : Set ℝ :=
  {j | j ≠ 0 ∧ CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0 ∧
    d.realProjection j ≠ 1 ∧ d.realProjection j ≠ d.e}

theorem uncharged_trace_continuous (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w) :
    ContinuousOn (boundaryTrace W) (unchargedBoundary d) := by
  apply boundaryTrace_continuousOn
  intro j hj
  obtain ⟨θ,v,hθ,heθ,hθexp,hv⟩ := uncharged_boundary_limits d h hΘ hW hexp hder
    hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
  exact ⟨v,hv⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
