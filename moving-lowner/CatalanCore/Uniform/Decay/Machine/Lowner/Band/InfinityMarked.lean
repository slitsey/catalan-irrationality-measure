module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityPath
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityMatching
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityPrimitive

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux Integrals Integrals.InfinityFactors MeasureTheory

noncomputable def phaseInfinityValue (d : Data) : ℂ :=
  ∫ t in Ioo (0 : ℝ) 1, (phasePolynomial d 2).eval (t : ℂ)/
    ((fromData d).denominator 2 t*(fromData d).radical 2 t)

noncomputable def levelInfinityValue (d : Data) : ℂ :=
  ∫ t in Ioo (0 : ℝ) 1, (levelPolynomial d 2).eval (t : ℂ)/
    ((fromData d).denominator 2 t*(fromData d).radical 2 t)

theorem infinity_phase_value (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree ≤ d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree ≤ 2*d.P.natDegree-2) (hr : Even d.roots.length)
    {Θ K : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hK : AnalyticAt ℂ K 0)
    (hKe : K =ᶠ[𝓝[upper] (0 : ℂ)] (fun u => Θ (deck u))) :
    K 0 = phaseInfinityValue d := by
  have hd := deck_infinity_path_tendsto (fromData d) (fromData_valid d h) 2 (by decide)
  have hk := hK.continuousAt.tendsto.comp (hd.mono_right nhdsWithin_le_nhds)
  have he : (fun t => Θ ((fromData d).liftedPath 2 t)) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun t => K (deck ((fromData d).liftedPath 2 t))) := by
    filter_upwards [hd.eventually hKe] with t ht
    simpa only [deck_deck] using ht.symm
  have hp := phase_value d h hN hD hr hΘ hΘ0 hexp 2 (by decide)
  exact tendsto_nhds_unique (hk.congr' he.symm) hp

theorem infinity_marked_germs (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree ≤ d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree ≤ 2*d.P.natDegree-2) (hr : Even d.roots.length)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hW : DifferentiableOn ℂ W upper)
    (hder : ∀ w ∈ upper, HasDerivAt W (Θ w*zPrime d.η w) w)
    (hmark : phaseInfinityValue d = (Real.pi : ℂ)*I) :
    ∃ R B : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ AnalyticAt ℂ B 0 ∧
      (fun u => Θ (deck u)) =ᶠ[𝓝[upper] (0 : ℂ)] (fun u => (Real.pi : ℂ)*I+u^2*R u) ∧
      (fun u => W (deck u)-(Real.pi : ℂ)*I*d.z u) =ᶠ[𝓝[upper] (0 : ℂ)] B := by
  obtain ⟨q,hm⟩ := infinityMatching_of_N1 d h hN hD hr
  obtain ⟨K,R,hK,hR,hKe,hKq⟩ := infinity_phase_quadratic d h hm hΘ hexp
  have hK0 := (infinity_phase_value d h hN hD hr hΘ hΘ0 hexp hK hKe).trans hmark
  obtain ⟨B,hB,hBe⟩ := infinity_primitive_extension d hW hder hR hKe hKq
  refine ⟨R,B,hR,hB,?_,?_⟩
  · filter_upwards [hKe] with u hu
    rw [← hu,hKq,hK0]
  · simpa only [hK0] using hBe.symm

#print axioms infinity_phase_value
#print axioms infinity_marked_germs

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
