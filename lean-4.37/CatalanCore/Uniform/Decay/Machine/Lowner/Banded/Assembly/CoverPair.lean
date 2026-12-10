module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.CoverNumbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Numbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Support
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverArcData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverFreeArc
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open LownerSheet CoverAux

/-- Change the proved starting value without transporting the actual arc or
its measures through an equality recursor. -/
noncomputable def arc_relevel {J v w : ℝ} (A : ArcData J v) (h : v=w) : ArcData J w where
  a := A.a
  b := A.b
  ordered := A.ordered
  gamma := A.gamma
  dGamma := A.dGamma
  W := A.W
  V := A.V
  measurable := A.measurable
  continuous := A.continuous
  W_continuous := A.W_continuous
  V_continuous := A.V_continuous
  gamma_derivative := A.gamma_derivative
  W_derivative := A.W_derivative
  V_derivative := A.V_derivative
  nonnegative := A.nonnegative
  start := A.start
  start_W := A.start_W
  start_V := A.start_V.trans h
  tip_W := A.tip_W
  tip_V := A.tip_V

/-- Assemble the actual Cover height arc and real charge into the exact
Numbers interface. Only the real-system analytic jump data and decomposition
remain external; mass, field/potential identity, infinity and arc equilibrium
are all derived. This handles regular and quadratic endpoints uniformly. -/
noncomputable def clocked_numbers_charge {D : ClassDRationalDesign} (n : Numbers D)
    (leg : AnalyticLeg) (ha : leg.γ 0=(n.data.ξ:ℂ)+(n.data.η:ℂ)*I)
    (hJ : leg.γ 1=(n.J:ℂ)) (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    (clock : ClockedLift leg n.data.ξ n.data.η n.toNumbersAlgebra.potential)
    {endpoint : ℂ} (B : BandArc.HeightArc n.data.ξ n.data.η n.toNumbersAlgebra.potential endpoint)
    (hc : clock.clock 1=B.b-B.a)
    (hsync : ∀ t ∈ Icc (0:ℝ) 1,B.gamma (B.b-clock.clock t)=leg.γ (t:ℂ))
    (hraw : B.lift B.a=(Band.rawLift n.data n.J:ℂ))
    (hfree : FreeArcHypotheses (reflectedPotential leg n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.potential)) n.J leg.range)
    (ν : Measure ℂ) (hreal : ∀ᵐ z ∂ν,z.im=0)
    {ι : Type} [Fintype ι] (S : LegSystem ι)
    (data : AnalyticData D S (Energy.arcPair B.gamma B.a B.b+ν)
      (reflectedField (physicalTheta leg n.data.ξ n.data.η n.J
        (Band.continuedPotential n.toNumbersAlgebra.phase))))
    (hcarrier : leg.range ⊆ S.supp)
    (hrealDecomp : ν+D.nodeMeasure=pieceMeasure n.gaps+bandsMeasure n.physicalPhase n.bands) :
    n.ChargeData := by
  have hstart : B.gamma B.a=(n.J:ℂ) := by
    rw [BandArc.HeightArc.gamma,hraw]
    change n.data.z (Band.rawLift n.data n.J:ℂ)=(n.J:ℂ)
    rw [Data.z_ofReal,Band.rawLift_projection n.data n.admissible.η_pos]
  let A0 := coverArcData n.data n.admissible n.endpoints_uncharged
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1 B hstart
  have hvalue : (Band.continuedPotential (Integrals.coverSecond n.data n.toNumbersAlgebra.phase)
      (B.lift B.a)).re=n.physicalV n.J := by
    rw [hraw]
    exact n.physicalV_J.symm
  let A := arc_relevel A0 hvalue
  have hprim := numbers_cover_primitive n S leg ha hJ hup clock hcarrier
  have hlim := numbers_cover_limits n leg ha hJ hup
  have hz : ∀ z ∈ leg.range,reflectedPotential leg n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.potential) z=0 :=
    fun z hz => reflectedPotential_zero_arc leg (fun z hz => leg_range_nonnegative leg hJ hup hz) hz
  apply numbers_charge_of_analytic n data hprim
    (arc_real_symmetric B.gamma B.a B.b ν hreal) hlim.1 hlim.2.1 hfree
    (clocked_pair_upper_support clock hJ hup B.gamma_measurable B.gamma_continuous hc hsync ν hreal)
    hz (numbers_cover_real_trace n leg ha hJ hup) A ν hreal
  · rfl
  · exact clocked_pair_carrier clock B.gamma_measurable hc hsync
  · exact hrealDecomp

noncomputable def band_numbers_charge {D : ClassDRationalDesign} (n : Numbers D)
    {endpoint : ℂ} (P : BandArc.HeightClockPair n.data n.toNumbersAlgebra.potential endpoint)
    (hJ : P.geometry.leg.γ 1=(n.J:ℂ))
    (hraw : P.arc.lift P.arc.a=(Band.rawLift n.data n.J:ℂ))
    (ν : Measure ℂ) (hreal : ∀ᵐ z ∂ν,z.im=0)
    {ι : Type} [Fintype ι] (S : LegSystem ι)
    (data : AnalyticData D S (Energy.arcPair P.arc.gamma P.arc.a P.arc.b+ν)
      (reflectedField (physicalTheta P.geometry.leg n.data.ξ n.data.η n.J
        (Band.continuedPotential n.toNumbersAlgebra.phase))))
    (hcarrier : P.geometry.leg.range ⊆ S.supp)
    (hrealDecomp : ν+D.nodeMeasure=pieceMeasure n.gaps+bandsMeasure n.physicalPhase n.bands) :
    n.ChargeData := by
  have hp := n.toNumbersAlgebra.phase_spec
  exact clocked_numbers_charge n P.geometry.leg P.geometry.tip hJ P.geometry.upper
    P.geometry.clocked P.arc P.mass_clock.symm P.parameter_eq hraw
    (bandPair_freeArc n.data n.admissible P hJ n.toNumbersAlgebra.potential_differentiable
      (n.data.potential_odd hp.1 hp.2.2.2)) ν hreal S data hcarrier hrealDecomp
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.clocked_numbers_charge
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.band_numbers_charge
