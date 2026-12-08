module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.CoverNumbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcJump
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.FreeArc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ClockComplex
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.FromReal
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.RegularSpherePair
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
open Set Filter Topology Complex MeasureTheory
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Decay.ComplexEnergy
open CatalanCore.Uniform.Decay.Class
open LownerSheet CoverAux Assembly

/-- The regular-end shore jump follows from the actual Numbers height check
and the pair's downward terminal tangent. -/
theorem numbers_regular_jump {D : ClassDRationalDesign} (n : Numbers D)
    (P : BandArc.RegularHeightClockPair n.data n.toNumbersAlgebra.potential n.J) :
    ∀ t ∈ Ioo (0:ℝ) 1,GJump P.geometry.leg (fun τ => P.geometry.clocked.p τ/(Real.pi:ℂ))
      (fun z => physicalTheta P.geometry.leg n.data.ξ n.data.η n.J
        (Band.continuedPotential n.toNumbersAlgebra.phase) z-(Real.pi:ℂ)*I) t := by
  have hp := n.toNumbersAlgebra.phase_spec
  have hW := n.toNumbersAlgebra.potential_differentiable
  have hΘC := continuedPotential_hol hp.1
  have hΘodd := continuedPotential_odd hp.1 hp.2.2.2
  have hWodd := continuedPotential_odd hW (n.data.potential_odd hp.1 hp.2.2.2)
  have hdc : ∀ w ∈ upper,HasDerivAt (Band.continuedPotential n.toNumbersAlgebra.potential)
      (Band.continuedPotential n.toNumbersAlgebra.phase w*deriv (projection n.data.ξ n.data.η) w) w := by
    intro w hw
    rw [Band.continuedPotential_eq hp.1.continuousOn hw,(hasDerivAt_projection n.data.ξ n.data.η hw).deriv]
    have hh := Band.continuedPotential_hasDerivAt hW hw
    rw [n.toNumbersAlgebra.potential_derivative w hw] at hh
    exact hh
  have hclosed := Band.continuedPotential_continuous n.data n.admissible n.endpoints_uncharged
    hp.1 hW hp.2.1 n.toNumbersAlgebra.potential_derivative
  have hb : Tendsto (Band.continuedPotential n.toNumbersAlgebra.potential)
      (𝓝[upper] (rawRealSheet n.data.ξ n.data.η n.J))
      (𝓝 (Band.continuedPotential n.toNumbersAlgebra.potential (rawRealSheet n.data.ξ n.data.η n.J))) := by
    rw [rawRealSheet_eq_coordinate]
    exact continuedPotential_boundary hclosed (ne_of_gt (Primitive.w_positive _ _ _ n.admissible.η_pos))
  have hk : (Band.continuedPotential n.toNumbersAlgebra.potential
      (rawRealSheet n.data.ξ n.data.η n.J)).im<0 := by
    rw [rawRealSheet_eq_coordinate]
    exact n.raw_height
  intro t ht
  exact clocked_physical_jump P.geometry.leg n.admissible.η_pos P.geometry.tip P.junction
    P.geometry.upper P.geometry.tangent hΘC hΘodd (continuedPotential_hol hW).continuousOn
    hWodd hdc hb hk (P.geometry.clocked.continued hW) ht

theorem regular_pair_freeArc {D : ClassDRationalDesign} (n : Numbers D)
    (P : BandArc.RegularHeightClockPair n.data n.toNumbersAlgebra.potential n.J) :
    FreeArcHypotheses (reflectedPotential P.geometry.leg n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.potential)) n.J P.geometry.leg.range := by
  have hW := n.toNumbersAlgebra.potential_differentiable
  have hp := n.toNumbersAlgebra.phase_spec
  let C := P.geometry.clocked.continued hW
  have hc := C.complex_cubic_clock P.geometry.lift_tip (continuedPotential_hol hW) P.geometry.clock_eq
  exact physical_freeArc P.geometry.leg n.admissible.η_pos P.positive P.geometry.tip P.junction P.geometry.upper
    (continuedPotential_hol hW) (continuedPotential_odd hW (n.data.potential_odd hp.1 hp.2.2.2))
    C P.geometry.lift_tip P.geometry.lift_deriv_tip hc

noncomputable def regular_numbers_charge {D : ClassDRationalDesign} (n : Numbers D)
    (P : BandArc.RegularHeightClockPair n.data n.toNumbersAlgebra.potential n.J)
    (ν : MeasureTheory.Measure ℂ) (hreal : ∀ᵐ z ∂ν,z.im=0)
    {ι : Type} [Fintype ι] (S : LegSystem ι)
    (data : AnalyticData D S (Energy.arcPair P.arc.gamma P.arc.a P.arc.b+ν)
      (reflectedField (physicalTheta P.geometry.leg n.data.ξ n.data.η n.J
        (Band.continuedPotential n.toNumbersAlgebra.phase))))
    (hcarrier : P.geometry.leg.range ⊆ S.supp)
    (hrealDecomp : ν+D.nodeMeasure=pieceMeasure n.gaps+bandsMeasure n.physicalPhase n.bands) :
    n.ChargeData := by
  exact clocked_numbers_charge n P.geometry.leg P.geometry.tip P.junction P.geometry.upper
    P.geometry.clocked P.arc P.mass_clock.symm P.parameter_eq P.raw_start (regular_pair_freeArc n P)
    ν hreal S data hcarrier hrealDecomp

noncomputable def regular_numbers_charge_from_real {D : ClassDRationalDesign} (n : Numbers D)
    (P : BandArc.RegularHeightClockPair n.data n.toNumbersAlgebra.potential n.J)
    (ν : Measure ℂ) (hreal : ∀ᵐ z ∂ν,z.im=0) {bν Aν : ℝ} (hνball : BallMajA ν bν Aν 1)
    {κ : Type} [Fintype κ] (R : LegSystem κ) (hR : ∀ z ∈ R.supp,z.im=0)
    (hvertex : (n.J:ℂ) ∈ R.Sg)
    (hνR : ∀ᵐ z ∂ν,z ∈ R.supp) (hnR : ∀ᵐ z ∂D.nodeMeasure,z ∈ R.supp)
    (hrealT : ∀ z ∉ R.supp,R.T z=cauchyTransform ν z-cauchyTransform D.nodeMeasure z)
    (hReal : ∀ i t,t ∈ Ioo (0:ℝ) 1 → GJump (R.L i) (R.h i)
      (reflectedField (physicalTheta P.geometry.leg n.data.ξ n.data.η n.J
        (Band.continuedPotential n.toNumbersAlgebra.phase))) t)
    (hAxis : ∀ x : ℝ,(x:ℂ) ∉ R.supp → DifferentiableAt ℂ
      (reflectedField (physicalTheta P.geometry.leg n.data.ξ n.data.η n.J
        (Band.continuedPotential n.toNumbersAlgebra.phase))) (x:ℂ))
    (hrealDecomp : ν+D.nodeMeasure=pieceMeasure n.gaps+bandsMeasure n.physicalPhase n.bands) :
    n.ChargeData := by
  let K := Classical.choose P.chord
  have hchord := (Classical.choose_spec P.chord).2
  let S := clockedSystem P.geometry.clocked P.junction P.geometry.upper R hR hvertex
  let data := clocked_system_analytic_data D n.data n.admissible n.endpoints_uncharged
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1
    P.geometry.leg n.J P.geometry.tip P.junction P.geometry.upper P.geometry.clocked P.arc
    P.mass_clock.symm P.parameter_eq hchord ν hνball R hR hvertex hνR hnR hrealT (numbers_regular_jump n P) hReal hAxis
  have hcarrier : P.geometry.leg.range ⊆ S.supp := by
    intro z hz
    change z ∈ (physicalSystemWithReal P.geometry.leg P.junction P.geometry.upper _ _ R hR hvertex).supp
    rw [physicalSystemWithReal_support]
    exact Or.inl (Or.inl hz)
  exact regular_numbers_charge n P ν hreal S data hcarrier hrealDecomp
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.numbers_regular_jump
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.regular_pair_freeArc
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.regular_numbers_charge
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.regular_numbers_charge_from_real

