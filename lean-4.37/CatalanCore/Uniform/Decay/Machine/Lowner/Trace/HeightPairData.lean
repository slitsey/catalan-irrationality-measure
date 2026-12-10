module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.HeightPair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Real
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set Filter Topology

/-- The same actual height arc and analytic clocked leg, with their exact charge parameter. -/
structure HeightClockPair (ξ η : ℝ) (charges : List (ℝ × ℝ)) (j : ℝ) where
  duration : ℝ
  positive : 0<duration
  eta_pos : 0<η
  endpoint : ℂ
  endpoint_eq : endpoint=CoverAux.deck (Primitive.w ξ η j:ℂ)
  geometry : Arc.ClockedLeg ξ η (potential ξ η charges) duration endpoint
  arc : Simple.LiftArc ξ η charges j
  start : arc.a=0
  finish : arc.b=duration
  parameter_eq : ∀ σ ∈ Icc (0:ℝ) 1,
    arc.gamma (arc.b-geometry.clocked.clock σ)=geometry.leg.γ (σ:ℂ)
  mass_clock : arc.b-arc.a=geometry.clocked.clock 1
  chord : ∃ K : ℝ, 0≤K ∧ ∀ s ∈ Icc arc.a arc.b, ∀ t ∈ Icc arc.a arc.b,
    |s-t|≤K*‖arc.gamma s-arc.gamma t‖

 theorem HeightClockPair.junction {ξ η j : ℝ} {charges : List (ℝ × ℝ)}
    (H : HeightClockPair ξ η charges j) : H.geometry.leg.γ 1=(j:ℂ) := by
  rw [H.geometry.finish,H.endpoint_eq,CoverAux.projection_deck,
    projection_real_coordinate ξ η j H.eta_pos]

 theorem exists_height_clock_pair_data_of_finiteEnd {ξ η j : ℝ} {charges : List (ℝ × ℝ)}
    {X : Type*} [TopologicalSpace X]
    {E : Arc.Ends (potential ξ η charges) X} {e : Fin 3}
    {A : Arc.LevelArc I E e} (F : Arc.FiniteEnd A)
    (hη : 0<η) (hm : Moments ξ η charges)
    (hhol : ∀ z, 0<z.im → AnalyticAt ℂ (potential ξ η charges) z)
    (hord : analyticOrderAt (potential ξ η charges) I=3)
    (hreg : ∀ z ∈ Arc.PositiveLocus (potential ξ η charges), deriv (potential ξ η charges) z ≠ 0)
    (hodd : ∀ w ∈ CoverAux.upper, potential ξ η charges (CoverAux.deck w) = -potential ξ η charges w)
    (hend : CoverAux.deck F.point=(Primitive.w ξ η j:ℂ))
    (hext : F.extension F.point=potential ξ η charges F.point)
    (hoddEnd : potential ξ η charges (CoverAux.deck F.point) = -potential ξ η charges F.point)
    (hreal : F.point.im=0)
    (htan : (CoverAux.zPrime η F.point*((deriv F.extension F.point)⁻¹*I)).im<0) :
    Nonempty (HeightClockPair ξ η charges j) := by
  obtain ⟨C,B,ha,hb,hsync,hmass,K,hK,hchord⟩ :=
    exists_height_clock_pair_of_finiteEnd F hη hm hhol hord hreg hodd hend hext hoddEnd hreal htan
  have he : F.point=CoverAux.deck (Primitive.w ξ η j:ℂ) := by
    simpa only [CoverAux.deck_deck] using congrArg CoverAux.deck hend
  exact ⟨⟨F.bound,F.positive,hη,F.point,he,C,B,ha,hb,hsync,hmass,K,hK,hchord⟩⟩

#print axioms exists_height_clock_pair_data_of_finiteEnd
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace
