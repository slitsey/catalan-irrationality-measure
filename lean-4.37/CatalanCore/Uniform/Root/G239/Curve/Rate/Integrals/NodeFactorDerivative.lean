module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology

theorem node_factor_derivative (f u : ℝ → ℂ) (s₀ : ℝ) (d : ℂ)
    (hd : HasDerivAt f d s₀) (hu : ContinuousAt u s₀)
    (he : ∀ᶠ s in 𝓝 s₀,f s=f s₀+((s-s₀ : ℝ) : ℂ)*u s) : u s₀=d := by
  have hsame : dslope f s₀ =ᶠ[𝓝[≠] s₀] u := by
    have hne : ∀ᶠ s in 𝓝[≠] s₀,s≠s₀ := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,hne] with s hs hne
    have hh := sub_smul_dslope f s₀ s
    rw [hs] at hh
    have hn : ((s-s₀ : ℝ) : ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr hne
    apply mul_left_cancel₀ hn
    simpa only [Complex.real_smul,add_sub_cancel_left] using hh
  have hds : Tendsto (dslope f s₀) (𝓝[≠] s₀) (𝓝 d) := by
    have hc : Tendsto (dslope f s₀) (𝓝[≠] s₀) (𝓝 (dslope f s₀ s₀)) :=
      (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [dslope_same,hd.deriv] using hc
  have hdu : Tendsto u (𝓝[≠] s₀) (𝓝 d) := hds.congr' hsame
  exact tendsto_nhds_unique (hu.tendsto.mono_left nhdsWithin_le_nhds) hdu

#print axioms node_factor_derivative
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
