module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Pair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.SphereEnds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux Band
 theorem exists_pair_of_band_certificate (d : Data) (h : d.Admissible)
    (c : BandCertificate d) (hu : EndpointsUncharged d) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w)
    (hodd : ∀ w ∈ upper, Θ (deck w) = -Θ w)
    (hN : d.N.natDegree≤d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2) (hr : Even d.roots.length)
    (hphase : phaseInfinityValue d=(Real.pi:ℂ)*I) (hH : HRootsReal d)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands)
    (hHL : CoverAux.eval d.H (iv.1:ℂ) ≠ 0) (hHR : CoverAux.eval d.H (iv.2:ℂ) ≠ 0)
    (hcL : d.roots.count iv.1=1) (hcR : d.roots.count iv.2=1)
    (hband : ∀ x ∈ Icc iv.1 iv.2, rawTrace d (d.potential Θ) x=0)
    (hleft : ∀ x < iv.1, rawTrace d (d.potential Θ) x<0)
    (hright : ∀ x > iv.2, 0<rawTrace d (d.potential Θ) x)
    {q J : ℝ} (hq : q ∈ Ioo iv.1 iv.2) (hJ : (J-iv.1)*(J-iv.2)=0)
    (hmark : (rawPhase d Θ q).im*(2*J-iv.1-iv.2)>0) :
    ∃ j : ℝ, ∃ P : HeightClockPair d (d.potential Θ) (j:ℂ),
      d.realProjection j=J ∧ P.geometry.leg.γ 1=(J:ℂ) := by
  have hW : DifferentiableOn ℂ (d.potential Θ) upper :=
    fun w hw => (d.potential_analyticAt hΘ hw).differentiableAt.differentiableWithinAt
  have hder : ∀ w ∈ upper, deriv (d.potential Θ) w=Θ w*zPrime d.η w :=
    fun w hw => (d.potential_hasDerivAt hΘ hw).deriv
  have hWo := d.potential_odd hΘ hodd
  have hreg := positive_locus_regular_of_HRootsReal d h hH (d.potential_I Θ) hexp hder
  have hord := d.potential_order_I h hΘ hΘ0 hexp
  obtain ⟨j,E,hjproj,hEe,hEp,hEh,hE1,hE2⟩ := c.band_sphere_ends h hu hΘ hW hΘ0
    (d.potential_I Θ) hexp hder hWo hN hD hr hphase hH hiv hHL hHR hcL hcR
    hband hleft hright hq hJ hmark
  have hj : j ≠ 0 := by
    intro hz
    have he : E.point 0=E.point 2 := by rw [hEp,hz]; rfl
    have hh := E.point_injective he
    norm_num at hh
  obtain ⟨A⟩ := Arc.exists_levelArc E (by norm_num)
    (fun z hz => d.potential_analyticAt hΘ hz) hord hreg 0
  have hfinite : ∃ (T : ℝ) (hT : 0<T), A.duration=Arc.Duration.finite T hT := by
    cases hd : A.duration with
    | finite T hT => exact ⟨T,hT,rfl⟩
    | infinite =>
      have hh := A.height_eq
      rw [hd,hEh] at hh
      exact False.elim (WithTop.top_ne_coe hh)
  obtain ⟨T,hT,hd⟩ := hfinite
  have hlim : Tendsto (fun t => (A.map t).val) (𝓝[<] T) (𝓝 (j:ℂ)) := by
    apply OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr
    have hh := A.end_limit
    rw [hEe,hEp,hd] at hh
    simpa [sphereEmbed,spherePoints,Arc.locusToHalfPlane,Arc.Duration.terminalFilter,Function.comp_def] using hh
  let F : FiniteEnd A := ⟨T,hT,hd,j,hj,hlim⟩
  have hJends : J=iv.1 ∨ J=iv.2 := (mul_eq_zero.mp hJ).imp sub_eq_zero.mp sub_eq_zero.mp
  have hJroot : J ∈ d.roots := by
    rcases hJends with hh|hh
    · rw [hh]; exact (c.endpoint_roots hiv).1
    · rw [hh]; exact (c.endpoint_roots hiv).2
  have hHJ : CoverAux.eval d.H (J:ℂ) ≠ 0 := by
    rcases hJends with hh|hh
    · simpa only [hh] using hHL
    · simpa only [hh] using hHR
  have hcJ : d.roots.count J=1 := by
    rcases hJends with hh|hh
    · simpa only [hh] using hcL
    · simpa only [hh] using hcR
  have hcoords : d.realProjection F.point=J := hjproj
  obtain ⟨P⟩ := F.exists_heightClockPair d h hΘ hW (d.potential_I Θ) hord hreg hWo
    (continuedPotential_continuous d h hu hΘ hW hexp hder) hexp hder
    (by rw [hcoords]; exact (hu J hJroot).1)
    (by rw [hcoords]; exact (hu J hJroot).2.1)
    (by rw [hcoords]; exact (hu J hJroot).2.2)
    (by rw [hcoords]; exact hHJ) (by rw [hcoords]; exact hcJ)
  refine ⟨j,P,hjproj,?_⟩
  rw [P.geometry.finish]
  change d.z (j:ℂ)=(J:ℂ)
  rw [d.z_ofReal,hjproj]
#print axioms exists_pair_of_band_certificate
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc

