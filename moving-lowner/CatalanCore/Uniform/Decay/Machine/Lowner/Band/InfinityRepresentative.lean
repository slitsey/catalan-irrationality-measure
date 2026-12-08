module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityClosed

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

/-- The primitive representative can agree with the actual remainder on
the entire upper cover while retaining its analytic germ at zero. -/
theorem infinity_physical_germs (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree ≤ d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree ≤ 2*d.P.natDegree-2) (hr : Even d.roots.length)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hW : DifferentiableOn ℂ W upper) (hW0 : W I = 0)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    (hmark : phaseInfinityValue d = (Real.pi : ℂ)*I) :
    ∃ f B : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ deriv f 0 = 0 ∧
      AnalyticAt ℂ B 0 ∧ B 0 = -levelInfinityValue d ∧
      (∀ᶠ u in 𝓝 (0 : ℂ), 0 ≤ u.im → u ≠ 0 →
        f u = continuedPotential Θ (deck u)-(Real.pi : ℂ)*I) ∧
      (∀ u ∈ upper, B u = W (deck u)-(Real.pi : ℂ)*I*d.z (deck u)) := by
  classical
  obtain ⟨f,B,hf,hf0,hfd,hB,hB0,hfe,hBe⟩ := infinity_closed_germs d h hN hD hr hΘ hΘ0 hexp hW hW0 hder hmark
  let R : ℂ → ℂ := fun u => if u ∈ upper then W (deck u)-(Real.pi : ℂ)*I*d.z u else B u
  have he : R =ᶠ[𝓝 (0 : ℂ)] B := by
    filter_upwards [hBe] with u hu
    dsimp only [R]
    by_cases hup : u ∈ upper
    · rw [if_pos hup,← continuedPotential_eq hW.continuousOn (deck_mem_upper hup)]
      exact (hu (le_of_lt hup) (upper_ne_zero hup)).symm
    · rw [if_neg hup]
  have hR : AnalyticAt ℂ R 0 := hB.congr he.symm
  refine ⟨f,R,hf,hf0,hfd,hR,?_,hfe,?_⟩
  · have hr0 : R 0 = B 0 := by simp [R,upper]
    exact hr0.trans hB0
  · intro u hu
    simp only [R,if_pos hu,Data.z_deck]

#print axioms infinity_physical_germs

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
