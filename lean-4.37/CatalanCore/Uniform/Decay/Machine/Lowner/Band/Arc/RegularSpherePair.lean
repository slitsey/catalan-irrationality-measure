module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.RegularEnd
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.SphereFinite
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Bank
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.RegularSphereEnds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux Band
structure RegularHeightClockPair (d : Data) (W : ℂ → ℂ) (J : ℝ) where
  duration : ℝ
  positive : 0<duration
  endpoint : ℂ
  endpoint_eq : endpoint=deck (rawLift d J:ℂ)
  geometry : Arc.ClockedLeg d.ξ d.η W duration endpoint
  arc : HeightArc d.ξ d.η W endpoint
  start : arc.a=0
  finish : arc.b=duration
  junction : geometry.leg.γ 1=(J:ℂ)
  raw_start : arc.lift arc.a=(rawLift d J:ℂ)
  parameter_eq : ∀ σ ∈ Icc (0:ℝ) 1,arc.gamma (arc.b-geometry.clocked.clock σ)=geometry.leg.γ (σ:ℂ)
  mass_clock : arc.b-arc.a=geometry.clocked.clock 1
  chord : ∃ K : ℝ,0≤K ∧ ∀ s ∈ Icc arc.a arc.b,∀ t ∈ Icc arc.a arc.b,
    |s-t|≤K*‖arc.gamma s-arc.gamma t‖
 theorem exists_regular_cover_pair (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀ w ∈ upper,Complex.exp (Θ w)=d.phaseExp w)
    (hodd : ∀ w ∈ upper,Θ (deck w) = -Θ w)
    (hN : d.N.natDegree≤d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2) (hr : Even d.roots.length)
    (hphase : phaseInfinityValue d=(Real.pi:ℂ)*I) (hH : HRootsReal d)
    {J : ℝ} (hp : CoverAux.eval d.P (J:ℂ) ≠ 0) (h1 : J ≠ 1) (he : J ≠ d.e)
    (hroot : ∀ r ∈ d.roots,J ≠ r) (hJ0 : rawTrace d (d.potential Θ) J=0)
    (hJd : 0<deriv (rawTrace d (d.potential Θ)) J)
    (hleft : ∀ x < J,rawTrace d (d.potential Θ) x<0)
    (hright : ∀ x > J,0<rawTrace d (d.potential Θ) x)
    (hheight : (rawPhase d (d.potential Θ) J).im<0) :
    Nonempty (RegularHeightClockPair d (d.potential Θ) J) := by
  have hW : DifferentiableOn ℂ (d.potential Θ) upper :=
    fun w hw => (d.potential_analyticAt hΘ hw).differentiableAt.differentiableWithinAt
  have hder : ∀ w ∈ upper,deriv (d.potential Θ) w=Θ w*zPrime d.η w :=
    fun w hw => (d.potential_hasDerivAt hΘ hw).deriv
  have hWo := d.potential_odd hΘ hodd
  have hreg := positive_locus_regular_of_HRootsReal d h hH (d.potential_I Θ) hexp hder
  have hord := d.potential_order_I h hΘ hΘ0 hexp
  obtain ⟨j,E,hjproj,hEe,hEp,hEh,hE1,hE2⟩ := regular_sphere_ends d h hu hΘ hW hΘ0
    (d.potential_I Θ) hexp hder hWo hN hD hr hphase hH hp h1 he hroot hJ0 hJd hleft hright
  obtain ⟨A⟩ := Arc.exists_levelArc E (by norm_num) (fun w hw => d.potential_analyticAt hΘ hw) hord hreg 0
  obtain ⟨F,hFj⟩ := finiteEnd_of_sphere A hEe hEp (by rw [hEh]; simp)
  have hcoords : d.realProjection F.point=J := by rw [hFj]; exact hjproj
  have hclosed := continuedPotential_continuous d h hu hΘ hW hexp hder
  have hbank := F.point_eq_deck_raw d h hcoords hW.continuousOn hclosed hheight
  have hw := rawLift_pos d h.η_pos J
  have hRw : d.realProjection (rawLift d J)=J := rawLift_projection d h.η_pos J
  have hphaseOdd := ordinary_phase_boundary_odd d h hΘ hΘ0 hexp hw.ne'
    (by simpa only [hRw] using hp) (by simpa only [hRw] using h1) (by simpa only [hRw] using he)
  have hrawPos : 0<(rawPhase d Θ J).re := by
    rw [←(rawTrace_hasDerivAt d h hΘ hW hexp hder hp h1 he hroot).deriv]
    exact hJd
  have hneg : (boundaryTrace Θ F.point).re<0 := by
    rw [hbank,hphaseOdd,Complex.neg_re]
    exact neg_neg_of_pos hrawPos
  obtain ⟨G,hGb,hGp,hTan⟩ := F.exists_regular_end d h hΘ hW hexp hder
    (by rw [hcoords]; exact hp) (by rw [hcoords]; exact h1) (by rw [hcoords]; exact he)
    (by rw [hcoords]; exact hroot) hneg
  obtain ⟨C,B,ha,hb,hsync,hmass,hchord⟩ := exists_regular_height_clock_pair (ξ := d.ξ) G h.η_pos (d.potential_I Θ)
    (fun w hw => d.potential_analyticAt hΘ hw) hord hreg hWo hclosed
    (by rw [hGp]; exact Complex.ofReal_ne_zero.mpr F.point_ne_zero) (by rw [hGp]; simp) hTan
  have hEnd : G.point=deck (rawLift d J:ℂ) := by rw [hGp,hbank]; simp only [deck,Complex.ofReal_neg,Complex.ofReal_inv]
  have hJunc : C.leg.γ 1=(J:ℂ) := by
    rw [C.finish,hGp]
    change d.z (F.point:ℂ)=(J:ℂ)
    rw [d.z_ofReal,hcoords]
  have hRaw : B.lift B.a=(rawLift d J:ℂ) := by rw [B.start,hEnd,deck_deck]
  exact ⟨⟨G.bound,G.positive,G.point,hEnd,C,B,ha,hb,hJunc,hRaw,hsync,hmass,hchord⟩⟩
#print axioms exists_regular_cover_pair
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc

