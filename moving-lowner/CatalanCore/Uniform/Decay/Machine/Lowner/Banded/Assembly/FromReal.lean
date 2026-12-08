module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.CoverPair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.System
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes CatalanCore.Decay.ComplexEnergy
open LownerSheet CoverAux

/-- The complete assembly from a marked Cover pair and the local real-system
facts. No mass, global potential identity, infinity limit, end growth or energy
identity is an input. -/
noncomputable def band_numbers_charge_from_real {D : ClassDRationalDesign} (n : Numbers D)
    {endpoint : ℂ} (P : BandArc.HeightClockPair n.data n.toNumbersAlgebra.potential endpoint)
    (hJ : P.geometry.leg.γ 1=(n.J:ℂ))
    (hraw : P.arc.lift P.arc.a=(Band.rawLift n.data n.J:ℂ))
    (ν : Measure ℂ) (hreal : ∀ᵐ z ∂ν,z.im=0) {bν Aν : ℝ} (hνball : BallMajA ν bν Aν 1)
    {κ : Type} [Fintype κ] (R : LegSystem κ) (hR : ∀ z ∈ R.supp,z.im=0)
    (hvertex : (n.J:ℂ) ∈ R.Sg)
    (hνR : ∀ᵐ z ∂ν,z ∈ R.supp) (hnR : ∀ᵐ z ∂D.nodeMeasure,z ∈ R.supp)
    (hrealT : ∀ z ∉ R.supp,R.T z=cauchyTransform ν z-cauchyTransform D.nodeMeasure z)
    (hArc : ∀ t ∈ Ioo (0:ℝ) 1,
      GJump P.geometry.leg (fun τ => P.geometry.clocked.p τ/(Real.pi:ℂ))
        (fun z => physicalTheta P.geometry.leg n.data.ξ n.data.η n.J
          (Band.continuedPotential n.toNumbersAlgebra.phase) z-(Real.pi:ℂ)*I) t)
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
  let S := clockedSystem P.geometry.clocked hJ P.geometry.upper R hR hvertex
  let data := clocked_system_analytic_data D n.data n.admissible n.endpoints_uncharged
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1
    P.geometry.leg n.J P.geometry.tip hJ P.geometry.upper P.geometry.clocked P.arc
    P.mass_clock.symm P.parameter_eq hchord ν hνball R hR hvertex hνR hnR hrealT hArc hReal hAxis
  have hcarrier : P.geometry.leg.range ⊆ S.supp := by
    intro z hz
    change z ∈ (physicalSystemWithReal P.geometry.leg hJ P.geometry.upper _ _ R hR hvertex).supp
    rw [physicalSystemWithReal_support]
    exact Or.inl (Or.inl hz)
  exact band_numbers_charge n P hJ hraw ν hreal S data hcarrier hrealDecomp
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.band_numbers_charge_from_real
