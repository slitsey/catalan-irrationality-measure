module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.AxisTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterPhase

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

/-- The canonical phase has one analytic square-coordinate germ whose real
and imaginary axes give the two real sides of any uncharged endpoint. -/
theorem raw_phase_square_axis_germ (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (a : ℝ) (hp : CoverAux.eval d.P (a : ℂ) ≠ 0) (h1 : a ≠ 1) (he : a ≠ d.e) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ K 0 = rawPhase d Θ a ∧
      ∃ r > 0, ∀ u ∈ ball (0 : ℂ) r ∩ closure quarter, (u^2).im = 0 →
        K u = rawPhase d Θ (a+(u^2).re) := by
  let j := rawLift d a
  have hj : 0 < j := rawLift_pos d h.η_pos a
  have hja : d.realProjection j = a := rawLift_projection d h.η_pos a
  obtain ⟨θ,hθ,heθ,_⟩ := continuous_phase_extension d h hΘ hexp hj.ne'
    (by simpa only [hja] using hp) (by simpa only [hja] using h1) (by simpa only [hja] using he)
  have hv : Tendsto Θ (𝓝[upper] (j : ℂ)) (𝓝 (rawPhase d Θ a)) :=
    tendsto_extendFrom ⟨θ j,(hθ.tendsto.mono_left nhdsWithin_le_nhds).congr' heθ⟩
  obtain ⟨K,hK,hK0,hKe,_⟩ := quarter_phase_extension d h hexp hj.ne'
    (by simpa only [hja] using hp) (by simpa only [hja] using h1) (by simpa only [hja] using he) hv
  obtain ⟨r,hr,haxis⟩ := quarter_raw_phase_germ d h hj hΘ hexp
    (by simpa only [hja] using hp) (by simpa only [hja] using h1) (by simpa only [hja] using he) hK hKe
  exact ⟨K,hK,hK0,r,hr,by simpa only [hja] using haxis⟩

#print axioms raw_phase_square_axis_germ

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
