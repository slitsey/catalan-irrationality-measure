module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityMarked

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux Integrals Integrals.InfinityFactors

theorem primitive_eq_potential (d : Data) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hW0 : W I = 0) (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w) :
    EqOn W (d.potential Θ) upper := by
  apply upper_open.eqOn_of_deriv_eq upper_convex.isPreconnected hW
    (fun w hw => (d.potential_hasDerivAt hΘ hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hder w hw).trans (d.potential_hasDerivAt hΘ hw).deriv.symm)
    I_mem_upper
  simp [hW0]

theorem infinity_level_value (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree ≤ d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree ≤ 2*d.P.natDegree-2) (hr : Even d.roots.length)
    {Θ W R B : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hW : DifferentiableOn ℂ W upper) (hW0 : W I = 0)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    (hR : AnalyticAt ℂ R 0) (hB : AnalyticAt ℂ B 0)
    (hRe : (fun u => Θ (deck u)) =ᶠ[𝓝[upper] (0 : ℂ)]
      (fun u => (Real.pi : ℂ)*I+u^2*R u))
    (hBe : (fun u => W (deck u)-(Real.pi : ℂ)*I*d.z u) =ᶠ[𝓝[upper] (0 : ℂ)] B) :
    B 0 = -levelInfinityValue d := by
  let F : ℂ → ℂ := fun u => u*projectionScaled d.ξ d.η u*R u-B u
  have hF : AnalyticAt ℂ F 0 :=
    ((analyticAt_id.mul (projectionScaled_analytic d)).mul hR).sub hB
  have he : (fun u => momentPrimitive d Θ (deck u)) =ᶠ[𝓝[upper] (0 : ℂ)] F := by
    filter_upwards [hRe,hBe,self_mem_nhdsWithin] with u hRu hBu hu
    change Θ (deck u) = (Real.pi : ℂ)*I+u^2*R u at hRu
    change W (deck u)-(Real.pi : ℂ)*I*d.z u = B u at hBu
    have hp := primitive_eq_potential d hΘ hW hW0 hder (deck_mem_upper hu)
    change momentPrimitive d Θ (deck u) = _
    rw [momentPrimitive,← hp,Data.z_deck,hRu]
    dsimp only [F]
    have hs : projectionScaled d.ξ d.η u = u*d.z u := projectionScaled_eq d.ξ d.η (upper_ne_zero hu)
    rw [hs]
    linear_combination -hBu
  have hd := deck_infinity_path_tendsto (fromData d) (fromData_valid d h) 2 (by decide)
  have hf := hF.continuousAt.tendsto.comp (hd.mono_right nhdsWithin_le_nhds)
  have ht : (fun t => momentPrimitive d Θ ((fromData d).liftedPath 2 t)) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun t => F (deck ((fromData d).liftedPath 2 t))) := by
    filter_upwards [hd.eventually he] with t ht
    simpa only [deck_deck] using ht
  have hv := level_value d h hN hD hr hΘ hΘ0 hexp 2 (by decide)
  have hh := tendsto_nhds_unique (hf.congr' ht.symm) hv
  change F 0 = levelInfinityValue d at hh
  dsimp only [F] at hh
  simp only [zero_mul,zero_sub] at hh
  linear_combination -hh

#print axioms infinity_level_value

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
