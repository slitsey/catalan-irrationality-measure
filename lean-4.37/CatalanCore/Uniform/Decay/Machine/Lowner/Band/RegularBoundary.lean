module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.FourEnds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.End

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem normalized_phase_odd (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) :
    ∀ w ∈ upper, Θ (deck w) = -Θ w := by
  have hd : ContinuousOn deck upper := fun w hw => (differentiableAt_deck hw).continuousAt.continuousWithinAt
  have hl : ContinuousOn (fun w => Θ (deck w)) upper :=
    hΘ.continuousOn.comp hd (fun w hw => deck_mem_upper hw)
  have hr : ContinuousOn (fun w => -Θ w) upper := hΘ.continuousOn.neg
  have he : EqOn (Complex.exp ∘ (fun w => Θ (deck w))) (Complex.exp ∘ (fun w => -Θ w)) upper := by
    intro w hw
    simp only [Function.comp_apply,hexp _ (deck_mem_upper hw),hexp w hw,
      d.phaseExp_deck h hw,Complex.exp_neg]
  exact hl.eqOn_of_eqOn_exp_comp hr upper_convex.isPreconnected he I_mem_upper
    (by simp only [deck_I,hΘ0,neg_zero])

theorem boundary_odd_of_two_limits {F : ℂ → ℂ} {j : ℝ} {v vD : ℂ} (hj : j ≠ 0)
    (hodd : ∀ w ∈ upper, F (deck w) = -F w)
    (ht : Tendsto F (𝓝[upper] (j : ℂ)) (𝓝 v))
    (htD : Tendsto F (𝓝[upper] ((-j⁻¹ : ℝ) : ℂ)) (𝓝 vD)) : vD = -v := by
  haveI := upper_nhds_real_neBot j
  have hl := htD.comp (deck_tendsto_upper_real hj)
  have he : (fun w => -F w) =ᶠ[𝓝[upper] (j : ℂ)] (fun w => F (deck w)) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hodd w hw).symm
  exact tendsto_nhds_unique hl (ht.neg.congr' he)

theorem ordinary_phase_boundary_odd (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e) :
    boundaryTrace Θ (-j⁻¹) = -boundaryTrace Θ j := by
  have hjD : -j⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hj)
  have hJD := realProjection_deck d j
  obtain ⟨θ,hθ,heθ,_⟩ := continuous_phase_extension d h hΘ.continuousOn hexp hj hp h1 he
  obtain ⟨θD,hθD,heθD,_⟩ := continuous_phase_extension d h hΘ.continuousOn hexp hjD
    (by simpa only [hJD] using hp) (by simpa only [hJD] using h1) (by simpa only [hJD] using he)
  apply boundary_odd_of_two_limits hj (normalized_phase_odd d h hΘ hΘ0 hexp)
  · exact tendsto_extendFrom ⟨θ j,(hθ.tendsto.mono_left nhdsWithin_le_nhds).congr' heθ⟩
  · exact tendsto_extendFrom ⟨θD ((-j⁻¹ : ℝ) : ℂ),(hθD.tendsto.mono_left nhdsWithin_le_nhds).congr' heθD⟩

#print axioms ordinary_phase_boundary_odd

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
