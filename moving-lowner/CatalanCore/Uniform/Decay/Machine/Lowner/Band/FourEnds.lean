module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.FiniteProjection
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.FiniteEnds

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

noncomputable def fourEndPoints (j : ℝ) : Fin 4 → OnePoint ℂ :=
  ![OnePoint.infty,((0 : ℂ) : OnePoint ℂ),((j : ℂ) : OnePoint ℂ),((-j⁻¹ : ℝ) : ℂ)]

def fourEndHeights (τ : ℝ) : Fin 4 → WithTop ℝ := ![⊤,⊤,(τ : WithTop ℝ),(-τ : ℝ)]

structure InfinityEndModels (W : ℂ → ℂ) : Prop where
  infinity_height : Tendsto (fun q : Upper => ((W q.val).im : WithTop ℝ)) (endFilter W OnePoint.infty) (𝓝 ⊤)
  zero_height : Tendsto (fun q : Upper => ((W q.val).im : WithTop ℝ)) (endFilter W ((0 : ℂ) : OnePoint ℂ)) (𝓝 ⊤)
  infinity_injective : ∃ U ∈ 𝓝 (OnePoint.infty : OnePoint ℂ),
    InjOn (fun q : Arc.Locus W => W q.val) {q | sphereEmbed (Arc.locusToHalfPlane q) ∈ U}
  zero_injective : ∃ U ∈ 𝓝 ((0 : ℂ) : OnePoint ℂ),
    InjOn (fun q : Arc.Locus W => W q.val) {q | sphereEmbed (Arc.locusToHalfPlane q) ∈ U}

theorem four_point_exhaustion (d : Data) (hη : 0 < d.η) {W : ℂ → ℂ} {J : ℝ}
    (hp : ∀ j : ℝ, j ≠ 0 → MapClusterPt ((j : ℂ) : OnePoint ℂ)
      (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed → d.realProjection j = J) :
    ∀ x, MapClusterPt x (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed →
      x ∈ range (fourEndPoints (rawLift d J)) := by
  intro x
  induction x using OnePoint.rec with
  | infty => intro hc; exact ⟨0,by simp [fourEndPoints]⟩
  | coe z =>
    intro hc
    have hi := finite_sphere_cluster_real hc
    have hz : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
    by_cases hzero : z.re = 0
    · refine ⟨1,?_⟩
      change ((0 : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ)
      rw [hz,hzero,Complex.ofReal_zero]
    have hproj : d.realProjection z.re = J := hp z.re hzero (by simpa only [← hz] using hc)
    rcases real_lift_cases d hη hzero with he | he
    · rw [hproj] at he
      refine ⟨2,?_⟩
      change ((rawLift d J : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ)
      rw [hz,he]
    · rw [hproj] at he
      refine ⟨3,?_⟩
      change (((-(rawLift d J)⁻¹ : ℝ) : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ)
      rw [hz,he]

theorem four_ends_of_simple_endpoint (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    {J : ℝ} (hJ : J ∈ d.roots) (hH : CoverAux.eval d.H (J : ℂ) ≠ 0)
    (hc : d.roots.count J = 1)
    (hproj : ∀ j : ℝ, j ≠ 0 → MapClusterPt ((j : ℂ) : OnePoint ℂ)
      (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed → d.realProjection j = J)
    (hInf : InfinityEndModels W) :
    ∃ E : FiniteEnds W 4, E.point = fourEndPoints (rawLift d J) ∧
      E.height = fourEndHeights (rawPhase d W J).im := by
  let j := rawLift d J
  have hj : 0 < j := rawLift_pos d h.η_pos J
  have hJR : d.realProjection j = J := rawLift_projection d h.η_pos J
  have hJD : d.realProjection (-j⁻¹) = J := (realProjection_deck d j).trans hJR
  have hjD : -j⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hj.ne')
  have huJ := hu J hJ
  obtain ⟨hheight,hlocal⟩ := simple_radical_boundary_end d h hΘ hW hexp hder hj.ne'
    (by simpa only [hJR] using huJ.1) (by simpa only [hJR] using huJ.2.1)
    (by simpa only [hJR] using huJ.2.2) (by simpa only [hJR] using hH) (by simpa only [hJR] using hc)
  obtain ⟨hheightD,hlocalD⟩ := simple_radical_boundary_end d h hΘ hW hexp hder hjD
    (by simpa only [hJD] using huJ.1) (by simpa only [hJD] using huJ.2.1)
    (by simpa only [hJD] using huJ.2.2) (by simpa only [hJD] using hH) (by simpa only [hJD] using hc)
  have ht : ∀ t : ℝ, t ≠ 0 → Tendsto W (𝓝[upper] (t : ℂ)) (𝓝 (boundaryTrace W t)) :=
    fun t ht => tendsto_extendFrom (all_finite_boundary_limits d h hu hΘ hW hexp hder t ht)
  have hoddB := boundary_odd_of_limits hodd ht hj.ne'
  let E : FiniteEnds W 4 := {
    point := fourEndPoints j
    exhaustion := four_point_exhaustion d h.η_pos hproj
    height := fourEndHeights (boundaryTrace W j).im
    height_limit := by
      intro e
      fin_cases e
      · exact hInf.infinity_height
      · exact hInf.zero_height
      · exact hheight
      · simpa [fourEndPoints,fourEndHeights,hoddB,endFilter] using hheightD
    local_injective := by
      intro e
      fin_cases e
      · exact hInf.infinity_injective
      · exact hInf.zero_injective
      · exact hlocal
      · exact hlocalD }
  exact ⟨E,rfl,rfl⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
