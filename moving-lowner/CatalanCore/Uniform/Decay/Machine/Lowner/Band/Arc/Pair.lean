module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.HeightPair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Level
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Set Complex Filter Topology CoverAux
structure HeightClockPair (d : Data) (W : ℂ → ℂ) (endpoint : ℂ) where
  duration : ℝ
  positive : 0<duration
  cubicEnd : Bool
  geometry : ClockedLeg d.ξ d.η W duration endpoint cubicEnd
  arc : HeightArc d.ξ d.η W endpoint
  start : arc.a=0
  finish : arc.b=duration
  parameter_eq : ∀ σ ∈ Icc (0:ℝ) 1,
    arc.gamma (arc.b-geometry.clocked.clock σ)=geometry.leg.γ (σ:ℂ)
  mass_clock : arc.b-arc.a=geometry.clocked.clock 1
  chord : ∃ K : ℝ, 0≤K ∧ ∀ s ∈ Icc arc.a arc.b, ∀ t ∈ Icc arc.a arc.b,
    |s-t|≤K*‖arc.gamma s-arc.gamma t‖
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)
 theorem exists_heightClockPair (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hW0 : W I=0) (hord : analyticOrderAt W I=3)
    (hreg : ∀ z ∈ Arc.PositiveLocus W, deriv W z ≠ 0)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hclosed : ContinuousOn (Band.continuedPotential W) Band.finiteClosedUpper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w=Θ w*zPrime d.η w)
    (hp : CoverAux.eval d.P (d.realProjection F.point:ℂ) ≠ 0)
    (h1 : d.realProjection F.point ≠ 1) (he : d.realProjection F.point ≠ d.e)
    (hH : CoverAux.eval d.H (d.realProjection F.point:ℂ) ≠ 0)
    (hc : d.roots.count (d.realProjection F.point)=1) :
    Nonempty (HeightClockPair d W (F.point:ℂ)) := by
  have hhol : ∀ z, z ∈ upper → AnalyticAt ℂ W z :=
    fun z hz => hW.analyticAt (upper_open.mem_nhds hz)
  obtain ⟨b,V,hV,hV0,hVe,hVord⟩ := F.exists_end_germ d h hΘ hW hexp hder hp h1 he hH hc
  obtain ⟨L⟩ := F.exists_analyticLift d h b hhol hord hreg hV hV0 hVe hVord
  obtain ⟨C,B,ha,hb,hsync,hmass,hchord⟩ := F.exists_height_clock_pair_using d h b L hW0 hhol hord hreg hodd
    hclosed hV hV0 hVe hVord
  exact ⟨⟨F.bound,F.positive,b,C,B,ha,hb,hsync,hmass,hchord⟩⟩

 theorem exists_cover_heightClockPair (d : Data) (h : d.Admissible) (hHreal : Band.HRootsReal d)
    (hu : Band.EndpointsUncharged d) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w) (hzero : Θ I=0)
    (hodd : ∀ w ∈ upper, Θ (deck w) = -Θ w)
    {X : Type*} [TopologicalSpace X] {E : Arc.Ends (d.potential Θ) X} {e : Fin 3}
    {A : Arc.LevelArc I E e} (F : FiniteEnd A)
    (hp : CoverAux.eval d.P (d.realProjection F.point:ℂ) ≠ 0)
    (h1 : d.realProjection F.point ≠ 1) (he : d.realProjection F.point ≠ d.e)
    (hc : d.roots.count (d.realProjection F.point)=1)
    (hHEnd : CoverAux.eval d.H (d.realProjection F.point:ℂ) ≠ 0) :
    Nonempty (HeightClockPair d (d.potential Θ) (F.point:ℂ)) := by
  have hW : DifferentiableOn ℂ (d.potential Θ) upper :=
    fun z hz => (d.potential_analyticAt hΘ hz).differentiableAt.differentiableWithinAt
  have hd : ∀ w ∈ upper, deriv (d.potential Θ) w=Θ w*zPrime d.η w :=
    fun w hw => (d.potential_hasDerivAt hΘ hw).deriv
  apply F.exists_heightClockPair d h hΘ hW (d.potential_I Θ) (d.potential_order_I h hΘ hzero hexp)
    (Band.positive_locus_regular_of_HRootsReal d h hHreal (d.potential_I Θ) hexp hd)
    (d.potential_odd hΘ hodd) (Band.continuedPotential_continuous d h hu hΘ hW hexp hd) hexp hd hp h1 he
  · exact hHEnd
  · exact hc
end FiniteEnd
#print axioms FiniteEnd.exists_heightClockPair
#print axioms FiniteEnd.exists_cover_heightClockPair
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc



