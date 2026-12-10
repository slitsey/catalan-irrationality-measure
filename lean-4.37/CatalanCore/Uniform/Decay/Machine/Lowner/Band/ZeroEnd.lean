module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.CubicInjectivity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterInverse
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.End

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

theorem transfer_quarter_injectivity (d : Data) (h : d.Admissible) {W V : ℂ → ℂ}
    {j : ℝ} (hj : j ≠ 0) {r : ℝ} (hr : 0 < r)
    (hi : InjOn V (ball (0 : ℂ) r ∩ quarter))
    (he : V =ᶠ[𝓝[quarter] (0 : ℂ)] (fun u => W (quarterLift d j u))) :
    ∃ ε > 0, InjOn W (ball (j : ℂ) ε ∩ upper) := by
  have ht : Tendsto (quarterCoordinate d j) (𝓝[upper] (j : ℂ)) (𝓝[quarter] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact (quarterCoordinate_tendsto d hj).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact quarterCoordinate_mem d h j hw
  have hVe := ht.eventually he
  have hsmall := (quarterCoordinate_tendsto d hj).eventually (ball_mem_nhds 0 hr)
  have hleft := quarterLift_coordinate_germ d h hj
  have hVeq : ∀ᶠ w in 𝓝[upper] (j : ℂ), V (quarterCoordinate d j w) = W w := by
    filter_upwards [hVe,hleft.filter_mono nhdsWithin_le_nhds] with w hw hwl
    change V (quarterCoordinate d j w) = W w
    rw [hw,hwl,id_eq]
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp
    (hsmall.and (hleft.and (eventually_nhdsWithin_iff.mp hVeq)))
  refine ⟨ε,hε,?_⟩
  intro a ha b hb hab
  have hA := hball (mem_ball.mp ha.1)
  have hB := hball (mem_ball.mp hb.1)
  have heq : quarterCoordinate d j a = quarterCoordinate d j b := hi
    ⟨hA.1,quarterCoordinate_mem d h j ha.2⟩ ⟨hB.1,quarterCoordinate_mem d h j hb.2⟩
    (by rw [hA.2.2 ha.2,hB.2.2 hb.2,hab])
  calc
    a = quarterLift d j (quarterCoordinate d j a) := hA.2.1.symm
    _ = quarterLift d j (quarterCoordinate d j b) := congrArg _ heq
    _ = b := hB.2.1

theorem zero_phase_boundary_injective (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hH : CoverAux.eval d.H (d.realProjection j : ℂ) ≠ 0)
    (hc : d.roots.count (d.realProjection j) = 1)
    (hzero : Tendsto Θ (𝓝[upper] (j : ℂ)) (𝓝 0)) :
    ∃ ε > 0, InjOn W (ball (j : ℂ) ε ∩ upper) := by
  obtain ⟨V,hV,hVe,ho⟩ := zero_phase_cubic_normal_form d h hW hexp hder hj hp h1 he hH hc hzero
  obtain ⟨r,hr,hi⟩ := cubic_injective_quarter hV ho
  exact transfer_quarter_injectivity d h hj hr hi hVe

theorem simple_radical_boundary_end (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hH : CoverAux.eval d.H (d.realProjection j : ℂ) ≠ 0)
    (hc : d.roots.count (d.realProjection j) = 1) :
    Tendsto (fun q : Upper => ((W q.val).im : WithTop ℝ)) (endFilter W (j : ℂ))
      (𝓝 ((boundaryTrace W j).im : WithTop ℝ)) ∧
    ∃ U ∈ 𝓝 ((j : ℂ) : OnePoint ℂ),
      InjOn (fun q : Arc.Locus W => W q.val)
        {q | sphereEmbed (Arc.locusToHalfPlane q) ∈ U} := by
  by_cases hn : boundaryTrace Θ j = 0
  · obtain ⟨θ,v,hθ,heθ,hθexp,hv⟩ := uncharged_boundary_limits d h hΘ.continuousOn hW hexp hder hj hp h1 he
    have hlim : Tendsto Θ (𝓝[upper] (j : ℂ)) (𝓝 (θ j)) :=
      (hθ.tendsto.mono_left nhdsWithin_le_nhds).congr' heθ
    have hval : boundaryTrace Θ j = θ j := extendFrom_eq (real_mem_closure_upper j) hlim
    have hz : θ j = 0 := hval.symm.trans hn
    rw [hz] at hlim
    obtain ⟨ε,hε,hi⟩ := zero_phase_boundary_injective d h hW hexp hder hj hp h1 he hH hc hlim
    exact ⟨finite_end_height j (tendsto_extendFrom ⟨v,hv⟩),finite_end_injectivity hε hi⟩
  · exact nonzero_phase_boundary_end d h hΘ hW hexp hder hj hp h1 he hn

#print axioms simple_radical_boundary_end

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
