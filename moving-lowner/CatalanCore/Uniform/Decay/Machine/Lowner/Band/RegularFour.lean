module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.RegularBoundary

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem finite_cluster_projection_of_unique_zero (d : Data) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    {J : ℝ} (hzero : ∀ x : ℝ, rawTrace d W x = 0 → x = J)
    {j : ℝ} (hj : j ≠ 0)
    (hc : MapClusterPt ((j : ℂ) : OnePoint ℂ)
      (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed) : d.realProjection j = J := by
  have ht : ∀ t : ℝ, t ≠ 0 → Tendsto W (𝓝[upper] (t : ℂ)) (𝓝 (boundaryTrace W t)) :=
    fun t ht => tendsto_extendFrom (all_finite_boundary_limits d h hu hΘ hW hexp hder t ht)
  have hb := (sphere_cluster_trace hc (ht j hj)).1
  have hs := boundaryTrace_signed d h.η_pos hodd ht hj
  apply hzero
  by_cases hpj : 0 < j
  · rw [if_pos hpj] at hs
    exact (congrArg Complex.re hs).symm.trans hb
  · rw [if_neg hpj] at hs
    have hh : realTrace W j = -rawTrace d W (d.realProjection j) := by
      change (boundaryTrace W j).re = -(rawPhase d W (d.realProjection j)).re
      simpa only [Complex.neg_re] using congrArg Complex.re hs
    exact neg_eq_zero.mp (hh.symm.trans hb)

theorem four_ends_of_regular_crossing (d : Data) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I = 0) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    {J : ℝ} (hp : CoverAux.eval d.P (J : ℂ) ≠ 0) (h1 : J ≠ 1) (he : J ≠ d.e)
    (hn : rawPhase d Θ J ≠ 0)
    (hzero : ∀ x : ℝ, rawTrace d W x = 0 → x = J)
    (hInf : InfinityEndModels W) :
    ∃ E : FiniteEnds W 4, E.point = fourEndPoints (rawLift d J) ∧
      E.height = fourEndHeights (rawPhase d W J).im := by
  let j := rawLift d J
  have hj : 0 < j := rawLift_pos d h.η_pos J
  have hJ : d.realProjection j = J := rawLift_projection d h.η_pos J
  have hjD : -j⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hj.ne')
  have hJD : d.realProjection (-j⁻¹) = J := (realProjection_deck d j).trans hJ
  have hphase := ordinary_phase_boundary_odd d h hΘ hΘ0 hexp hj.ne'
    (by simpa only [hJ] using hp) (by simpa only [hJ] using h1) (by simpa only [hJ] using he)
  have hnD : boundaryTrace Θ (-j⁻¹) ≠ 0 := by
    rw [hphase]
    exact neg_ne_zero.mpr hn
  obtain ⟨hl,hi⟩ := nonzero_phase_boundary_end d h hΘ hW hexp hder hj.ne'
    (by simpa only [hJ] using hp) (by simpa only [hJ] using h1) (by simpa only [hJ] using he) hn
  obtain ⟨hlD,hiD⟩ := nonzero_phase_boundary_end d h hΘ hW hexp hder hjD
    (by simpa only [hJD] using hp) (by simpa only [hJD] using h1) (by simpa only [hJD] using he) hnD
  have ht : ∀ t : ℝ, t ≠ 0 → Tendsto W (𝓝[upper] (t : ℂ)) (𝓝 (boundaryTrace W t)) :=
    fun t ht => tendsto_extendFrom (all_finite_boundary_limits d h hu hΘ hW hexp hder t ht)
  have hoddB := boundary_odd_of_limits hodd ht hj.ne'
  let E : FiniteEnds W 4 := {
    point := fourEndPoints j
    exhaustion := four_point_exhaustion d h.η_pos
      (fun t ht hc => finite_cluster_projection_of_unique_zero d h hu hΘ hW hexp hder hodd hzero ht hc)
    height := fourEndHeights (boundaryTrace W j).im
    height_limit := by
      intro e
      fin_cases e
      · exact hInf.infinity_height
      · exact hInf.zero_height
      · exact hl
      · simpa [fourEndPoints,fourEndHeights,hoddB,endFilter] using hlD
    local_injective := by
      intro e
      fin_cases e
      · exact hInf.infinity_injective
      · exact hInf.zero_injective
      · exact hi
      · exact hiD }
  exact ⟨E,rfl,rfl⟩

#print axioms four_ends_of_regular_crossing

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
