module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ContinuousLog
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

/-- A finite-order meromorphic exponential has only a logarithmic phase singularity.
The factor two allows the square-root denominator endpoints as well as ordinary charges. -/
theorem logarithmic_phase_germ {Θ g : ℂ → ℂ} (j : ℝ) (k : ℤ)
    (hΘ : DifferentiableOn ℂ Θ upper) (hg : AnalyticAt ℂ g (j : ℂ)) (hg₀ : g j ≠ 0)
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ),
      Complex.exp (2*Θ w) = (w-j)^k*g w) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (j : ℂ) ∧
      ∀ᶠ w in 𝓝[upper] (j : ℂ), 2*Θ w = (k : ℂ)*Complex.log (w-j)+K w := by
  let θ : ℂ → ℂ := fun w => 2*Θ w-(k : ℂ)*Complex.log (w-j)
  have hθ : DifferentiableOn ℂ θ upper := by
    intro w hw
    have hs : w-(j : ℂ) ∈ slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      right
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using ne_of_gt hw
    have hl := (((hasDerivAt_id w).sub_const (j : ℂ)).clog hs).differentiableAt
    exact (((hΘ.differentiableAt (upper_open.mem_nhds hw)).const_mul (2 : ℂ)).sub
      (hl.const_mul (k : ℂ))).differentiableWithinAt
  have hθexp : ∀ᶠ w in 𝓝[upper] (j : ℂ), Complex.exp (θ w) = g w := by
    filter_upwards [he,self_mem_nhdsWithin] with w hew hwu
    have hwj : w-(j : ℂ) ≠ 0 := by
      intro hh
      have hwj := sub_eq_zero.mp hh
      rw [hwj] at hwu
      simpa [upper] using hwu
    change Complex.exp (2*Θ w-(k : ℂ)*Complex.log (w-j)) = g w
    rw [Complex.exp_sub,Complex.exp_intCast_mul,Complex.exp_log hwj,hew]
    exact mul_div_cancel_left₀ _ (zpow_ne_zero _ hwj)
  obtain ⟨K,hK,heK⟩ := extend_log_across_real j hθ hg hg₀ hθexp
  refine ⟨K,hK,?_⟩
  filter_upwards [heK] with w hw
  change K w = 2*Θ w-(k : ℂ)*Complex.log (w-j) at hw
  linear_combination -hw

theorem meromorphic_phase_logarithmic {Θ F : ℂ → ℂ} (j : ℝ)
    (hΘ : DifferentiableOn ℂ Θ upper) (hF : MeromorphicAt F (j : ℂ))
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ), Complex.exp (2*Θ w) = F w) :
    ∃ k : ℤ, ∃ K : ℂ → ℂ, AnalyticAt ℂ K (j : ℂ) ∧
      ∀ᶠ w in 𝓝[upper] (j : ℂ), 2*Θ w = (k : ℂ)*Complex.log (w-j)+K w := by
  haveI : NeBot (𝓝[upper] (j : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (real_mem_closure_upper j)
  have hsub : upper ⊆ {(j : ℂ)}ᶜ := by
    intro w hw
    change w ≠ (j : ℂ)
    intro hew
    rw [hew] at hw
    simpa [upper] using hw
  have hord : meromorphicOrderAt F (j : ℂ) ≠ ⊤ := by
    intro hz
    have hzero := (meromorphicOrderAt_eq_top_iff.mp hz).filter_mono (nhdsWithin_mono _ hsub)
    obtain ⟨w,hw,hw0⟩ := (he.and hzero).exists
    exact Complex.exp_ne_zero _ (hw.trans hw0)
  let k : ℤ := (meromorphicOrderAt F (j : ℂ)).untop₀
  obtain ⟨g,hg,hg₀,hge⟩ := (meromorphicOrderAt_ne_top_iff hF).mp hord
  obtain ⟨K,hK,heK⟩ := logarithmic_phase_germ j k hΘ hg hg₀ (by
    filter_upwards [he,hge.filter_mono (nhdsWithin_mono _ hsub)] with w hw hgw
    exact hw.trans hgw)
  exact ⟨k,K,hK,heK⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
