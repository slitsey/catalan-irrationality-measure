module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Pair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIntervalGeometryNumbers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes CatalanCore.Decay.ComplexEnergy
open LownerSheet CoverAux Assembly

noncomputable def PairData.field {D : ClassDRationalDesign} {n : Numbers D} (P : PairData n) : ℂ → ℂ :=
  reflectedField (physicalTheta P.leg n.data.ξ n.data.η n.J (Band.continuedPotential n.toNumbersAlgebra.phase))

/-- The local real-axis inputs, on the literal Numbers interval index set.
All global physical charge, mass and energy identities are conclusions of the
assembly rather than fields of this interface. -/
structure RealData {D : ClassDRationalDesign} (n : Numbers D) (P : PairData n) where
  measure : Measure ℂ
  b : ℝ
  A : ℝ
  ball : BallMajA measure b A 1
  real : ∀ᵐ z ∂measure,z.im=0
  system : LegSystem (numbersIntervalSet n)
  system_real : ∀ z ∈ system.supp,z.im=0
  junction : (n.J:ℂ) ∈ system.Sg
  carrier : ∀ᵐ z ∂measure,z ∈ system.supp
  nodes_carrier : ∀ᵐ z ∂D.nodeMeasure,z ∈ system.supp
  transform : ∀ z ∉ system.supp,system.T z=cauchyTransform measure z-cauchyTransform D.nodeMeasure z
  jump : ∀ i t,t ∈ Ioo (0:ℝ) 1 → GJump (system.L i) (system.h i) P.field t
  axis : ∀ x : ℝ,(x:ℂ) ∉ system.supp → DifferentiableAt ℂ P.field (x:ℂ)
  decomposition : measure+D.nodeMeasure=pieceMeasure n.gaps+bandsMeasure n.physicalPhase n.bands

noncomputable def charge_of_real {D : ClassDRationalDesign} (n : Numbers D) (P : PairData n)
    (R : RealData n P) : n.ChargeData := by
  let K := Classical.choose P.chord
  have hchord := (Classical.choose_spec P.chord).2
  let S := clockedSystem P.clock P.junction P.upper R.system R.system_real R.junction
  let data := clocked_system_analytic_data D n.data n.admissible n.endpoints_uncharged
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1
    P.leg n.J P.tip P.junction P.upper P.clock P.arc P.mass_clock P.synchronization
    hchord R.measure R.ball R.system R.system_real R.junction R.carrier R.nodes_carrier
    R.transform P.jump R.jump R.axis
  have hcarrier : P.leg.range ⊆ S.supp := by
    intro z hz
    change z ∈ (physicalSystemWithReal P.leg P.junction P.upper _ _ R.system R.system_real R.junction).supp
    rw [physicalSystemWithReal_support]
    exact Or.inl (Or.inl hz)
  exact clocked_numbers_charge n P.leg P.tip P.junction P.upper P.clock P.arc P.mass_clock
    P.synchronization P.raw_start P.freeArc R.measure R.real S data hcarrier R.decomposition
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.charge_of_real
