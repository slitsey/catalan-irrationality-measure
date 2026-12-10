module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityRaw
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.RegularBoundary
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.CutExterior

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem rawPhase_limits_of_closed_germ (d : Data) (h : d.Admissible) {Θ f : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (hfe : ∀ᶠ u in 𝓝 (0 : ℂ), 0 ≤ u.im → u ≠ 0 →
      f u = continuedPotential Θ (deck u)-(Real.pi : ℂ)*I) :
    Tendsto (rawPhase d Θ) atBot (𝓝 (-(Real.pi : ℂ)*I)) ∧
      Tendsto (rawPhase d Θ) atTop (𝓝 ((Real.pi : ℂ)*I)) := by
  have hright : Tendsto (fun x => ((-(rawLift d x)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [rawLift,Function.comp_def,Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_zero,neg_zero]
      using Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Primitive.w_inv_tendsto_zero d.ξ d.η h.η_pos).neg
  have hleft : Tendsto (fun x => (rawLift d x : ℂ)) atBot (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (rawLift_tendsto_zero d h.η_pos)
  have hfl := hf.continuousAt.tendsto.comp hleft
  have hfr := hf.continuousAt.tendsto.comp hright
  rw [hf0] at hfl hfr
  constructor
  · have hh := (tendsto_const_nhds (x := -(Real.pi : ℂ)*I)).sub hfl
    simp only [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hleft.eventually hfe,(eventually_baseUncharged d h).1] with x hx hxu
    have hw := rawLift_pos d h.η_pos x
    have hv := hx (by simp) (Complex.ofReal_ne_zero.mpr hw.ne')
    have hJ := rawLift_projection d h.η_pos x
    have ho := ordinary_phase_boundary_odd d h hΘ hΘ0 hexp hw.ne'
      (by simpa only [hJ] using hxu.1) (by simpa only [hJ] using hxu.2.1)
      (by simpa only [hJ] using hxu.2.2)
    have hd : deck (rawLift d x : ℂ) = ((-(rawLift d x)⁻¹ : ℝ) : ℂ) := by simp [deck]
    rw [hd] at hv
    change f (rawLift d x) = boundaryTrace Θ (-(rawLift d x)⁻¹)-(Real.pi : ℂ)*I at hv
    rw [ho] at hv
    change -(Real.pi : ℂ)*I-f (rawLift d x) = boundaryTrace Θ (rawLift d x)
    linear_combination -hv
  · have hh := (tendsto_const_nhds (x := (Real.pi : ℂ)*I)).add hfr
    simp only [add_zero] at hh
    apply hh.congr'
    filter_upwards [hright.eventually hfe] with x hx
    have hw := rawLift_pos d h.η_pos x
    have hn : ((-(rawLift d x)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hw.ne'))
    have hv := hx (by simp) hn
    have hd : deck ((-(rawLift d x)⁻¹ : ℝ) : ℂ) = (rawLift d x : ℂ) := by simp [deck]
    rw [hd] at hv
    change f ((-(rawLift d x)⁻¹ : ℝ) : ℂ) = rawPhase d Θ x-(Real.pi : ℂ)*I at hv
    change (Real.pi : ℂ)*I+f ((-(rawLift d x)⁻¹ : ℝ) : ℂ) = rawPhase d Θ x
    linear_combination hv

#print axioms rawPhase_limits_of_closed_germ

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
