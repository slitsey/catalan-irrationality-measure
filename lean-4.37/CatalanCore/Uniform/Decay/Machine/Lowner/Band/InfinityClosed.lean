module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityBoundary

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem infinity_closed_germs (d : Data) (h : d.Admissible)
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
      (∀ᶠ u in 𝓝 (0 : ℂ), 0 ≤ u.im → u ≠ 0 →
        B u = continuedPotential W (deck u)-(Real.pi : ℂ)*I*d.z u) := by
  have hder' : ∀ w ∈ upper, HasDerivAt W (Θ w*zPrime d.η w) w := by
    intro w hw
    rw [← hder w hw]
    exact (hW.differentiableAt (upper_open.mem_nhds hw)).hasDerivAt
  obtain ⟨R,B,hR,hB,hRe,hBe⟩ := infinity_marked_germs d h hN hD hr hΘ hΘ0 hexp hW hder' hmark
  have hlevel := infinity_level_value d h hN hD hr hΘ hΘ0 hexp hW hW0 hder hR hB hRe hBe
  let f : ℂ → ℂ := fun u => u^2*R u
  have hf : AnalyticAt ℂ f 0 := (analyticAt_id.pow 2).mul hR
  have hfd : HasDerivAt f 0 0 := by
    have hh := ((hasDerivAt_id (0 : ℂ)).pow 2).mul hR.differentiableAt.hasDerivAt
    change HasDerivAt (fun u : ℂ => u^2*R u) ((2 : ℂ)*0^(2-1)*1*R 0+0^2*deriv R 0) 0 at hh
    simpa using hh
  have hphase := analytic_deck_closed_germ hΘ.continuousOn (analyticAt_const.add hf) hRe
  have hpot : ∀ᶠ u in 𝓝 (0 : ℂ), u ≠ 0 →
      AnalyticAt ℂ (fun u => (Real.pi : ℂ)*I*d.z u+B u) u := by
    filter_upwards [hB.eventually_analyticAt] with u hu hu0
    have hz : AnalyticAt ℂ d.z u := by
      change AnalyticAt ℂ (fun v : ℂ => (d.ξ : ℂ)+((d.η/2 : ℝ) : ℂ)*(v-v⁻¹)) u
      exact analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub (analyticAt_id.inv hu0)))
    exact ((analyticAt_const.mul analyticAt_const).mul hz).add hu
  have hwg : (fun u => W (deck u)) =ᶠ[𝓝[upper] (0 : ℂ)]
      (fun u => (Real.pi : ℂ)*I*d.z u+B u) := by
    filter_upwards [hBe] with u hu
    change W (deck u)-(Real.pi : ℂ)*I*d.z u = B u at hu
    linear_combination hu
  have hw := analytic_deck_closed_punctured_germ hW.continuousOn hpot hwg
  refine ⟨f,B,hf,by simp [f],hfd.deriv,hB,hlevel,?_,?_⟩
  · filter_upwards [hphase] with u hu hui hu0
    have hh := hu hui hu0
    change continuedPotential Θ (deck u) = (Real.pi : ℂ)*I+f u at hh
    linear_combination -hh
  · filter_upwards [hw] with u hu hui hu0
    have hh := hu hui hu0
    linear_combination -hh

#print axioms infinity_closed_germs

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
