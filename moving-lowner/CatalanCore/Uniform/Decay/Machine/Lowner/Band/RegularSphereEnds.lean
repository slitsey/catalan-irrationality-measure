module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.SphereEnds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.RegularFour

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

/-- The regular real crossing version of the band exhaustion: N1 finite
matching and N2 signs discharge every global end and regularity input. -/
theorem regular_sphere_ends (d : Data) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hΘ0 : Θ I = 0) (hW0 : W I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hN : d.N.natDegree ≤ d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree ≤ 2*d.P.natDegree-2) (hr : Even d.roots.length)
    (hphase : phaseInfinityValue d = (Real.pi : ℂ)*I) (hH : HRootsReal d)
    {J : ℝ} (hp : CoverAux.eval d.P (J : ℂ) ≠ 0) (h1 : J ≠ 1) (he : J ≠ d.e)
    (hroot : ∀ r ∈ d.roots, J ≠ r)
    (hJ0 : rawTrace d W J = 0) (hJd : 0 < deriv (rawTrace d W) J)
    (hleft : ∀ x < J, rawTrace d W x < 0)
    (hright : ∀ x > J, 0 < rawTrace d W x) :
    ∃ j : ℝ, ∃ E : Arc.Ends W (OnePoint ℂ),
      d.realProjection j = J ∧ E.embed = sphereEmbed ∧ E.point = spherePoints j ∧
      E.height 0 = ((|(rawPhase d W J).im| : ℝ) : WithTop ℝ) ∧ E.height 1 = ⊤ ∧ E.height 2 = ⊤ := by
  have hder' : ∀ w ∈ upper, HasDerivAt W (Θ w*zPrime d.η w) w := by
    intro w hw
    rw [← hder w hw]
    exact (hW.differentiableAt (upper_open.mem_nhds hw)).hasDerivAt
  have hInf := infinity_end_models_of_N1 d h hN hD hr hΘ hΘ0 hexp hW hder' hodd hphase
  have hreg := positive_locus_regular_of_HRootsReal d h hH hW0 hexp hder
  have heq := primitive_eq_potential d hΘ hW hW0 hder
  have hEq : W =ᶠ[𝓝 I] d.potential Θ := heq.eventuallyEq_of_mem (upper_open.mem_nhds I_mem_upper)
  have horder : analyticOrderAt W I = 3 :=
    (analyticOrderAt_congr hEq).trans (d.potential_order_I h hΘ hΘ0 hexp)
  have hzero : ∀ x : ℝ, rawTrace d W x = 0 → x = J := by
    intro x hx
    rcases lt_trichotomy x J with hlt | heq | hgt
    · have hh := hleft x hlt
      rw [hx] at hh
      exact False.elim (lt_irrefl _ hh)
    · exact heq
    · have hh := hright x hgt
      rw [hx] at hh
      exact False.elim (lt_irrefl _ hh)
  have hpd : (rawPhase d Θ J).re > 0 := by
    rw [← (rawTrace_hasDerivAt d h hΘ hW hexp hder hp h1 he hroot).deriv]
    exact hJd
  have hpn : rawPhase d Θ J ≠ 0 := by
    intro hh
    rw [hh,Complex.zero_re] at hpd
    exact lt_irrefl _ hpd
  obtain ⟨F,hFp,hFh⟩ := four_ends_of_regular_crossing d h hu hΘ hΘ0 hW hexp hder hodd
    hp h1 he hpn hzero hInf
  have hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z :=
    fun z hz => hW.analyticAt (upper_open.mem_nhds hz)
  obtain ⟨j,E,hj,hEe,hEp,hEh⟩ := three_ends_of_four (rawLift_pos d h.η_pos J) F hFp hFh hhol hreg horder
  refine ⟨j,E,?_,hEe,hEp,hEh⟩
  rcases hj with hj | hj
  · rw [hj]
    exact rawLift_projection d h.η_pos J
  · rw [hj,realProjection_deck]
    exact rawLift_projection d h.η_pos J

#print axioms regular_sphere_ends

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
