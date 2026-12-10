module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Gaps
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Curve

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
open Complex Set Filter Topology Polynomial CoverAux Band MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open CatalanCore.Decay.ComplexEnergy
variable {D : ClassDRationalDesign} (n : Numbers D)

/-- The explicitly external charge/ball/arc/field interface authorized in C20.
All finite lists and their analytic validity are supplied by Numbers below. -/
structure ChargeData where
  charge : Measure ℂ
  b : ℝ
  A : ℝ
  ball : BallMajA charge b A 1
  mass : charge.real univ=(D.blocks.totalMass:ℝ)
  symmetric : charge.map (star : ℂ → ℂ)=charge
  supportSet : Set ℂ
  freeArc : FreeArcHypotheses (idealGap D charge n.L) n.J supportSet
  support : ∀ z ∈ charge.support, 0 < z.im → z ∈ supportSet
  zero : ∀ z ∈ supportSet, idealGap D charge n.L z=0
  boundary : ∀ x : ℝ, idealGap D charge n.L x ≤ 0
  real_trace : ∀ x : ℝ, idealGap D charge n.L x = -2*n.physicalU x
  arc : Banded.ArcData n.J (n.physicalV n.J)
  realCharge : Measure ℂ
  realCharge_real : ∀ᵐ z ∂realCharge, z.im=0
  decomposition : charge=Energy.arcPair arc.gamma arc.a arc.b+realCharge
  arc_zero : ∀ᵐ z ∂Energy.arcPair arc.gamma arc.a arc.b, idealGap D charge n.L z=0
  real_decomposition : realCharge+D.nodeMeasure=pieceMeasure n.gaps+Banded.bandsMeasure n.physicalPhase n.bands

noncomputable def physicalData (c : n.ChargeData) :
    Banded.PhysicalData D n.L n.J n.physicalU n.physicalV n.physicalPhase n.phasePrimitive where
  charge := c.charge
  b := c.b
  A := c.A
  ball := c.ball
  mass := c.mass
  symmetric := c.symmetric
  supportSet := c.supportSet
  freeArc := c.freeArc
  support := c.support
  zero := c.zero
  boundary := c.boundary
  real_trace := c.real_trace
  U_continuous := n.physicalU_continuous
  V_derivative := n.physicalV_derivative
  phase_measurable := n.physicalPhase_measurable
  arc := c.arc
  realCharge := c.realCharge
  realCharge_real := c.realCharge_real
  decomposition := c.decomposition
  arc_zero := c.arc_zero
  gaps := n.gaps
  bands := n.bands
  real_decomposition := c.real_decomposition
  gaps_valid := n.gaps_valid
  bands_valid := n.bands_valid
  band_level := n.band_level
  phase_primitive := by
    intro B hB x hx
    obtain ⟨iv,hi,rfl⟩ := List.mem_map.mp hB
    apply n.phasePrimitive_derivative hi
    simpa only [uIcc_of_le (n.interval_order iv hi)] using hx

 theorem physical_probe_bound : ∀ x ∈ Icc (0 : ℝ) 1, 2*n.physicalU x ≤ n.rho := by
  intro x hx
  have h : ¬x<n.J := by linarith [hx.1,n.toNumbersAlgebra.J_negative]
  simpa only [physicalU,if_neg h] using n.probe_bound x hx

/-- Literal finite endpoint arithmetic: V contributes only endpoint values;
the occupied-band correction retains its first-primitive term. -/
noncomputable def endpointExpression : ℝ :=
  -2*n.toNumbersAlgebra.V n.J+
  (n.gaps.map fun B => B.w*(n.physicalV B.hi-n.physicalV B.lo)).sum+
  (n.bands.map fun B => B.base*(n.physicalV B.hi-n.physicalV B.lo)-
    B.level*(n.phasePrimitive B.hi-n.phasePrimitive B.lo)).sum-
  Banded.endpointDeficit D n.physicalV n.J

 theorem endpointValue_eq (c : n.ChargeData) : (n.physicalData c).endpointValue=n.endpointExpression := by
  simp only [Banded.PhysicalData.endpointValue,Energy.finiteValue,physicalData,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.map_map,Function.comp_def,
    Energy.blockValue,Energy.toRealBlock,Energy.bandValue,endpointExpression,n.physicalV_J]
  all_goals rfl

include n in
 theorem common_intervals (i : Fin D.blocks.common.n) : Icc ((D.blocks.common.block i).u:ℝ)
    ((D.blocks.common.block i).v:ℝ) ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  have hl : (0 : ℝ) ≤ (D.blocks.common.block i).u := by exact_mod_cast (n.common_bounds i).1
  have hr : ((D.blocks.common.block i).v : ℝ) ≤ 1 := by exact_mod_cast (n.common_bounds i).2
  exact ⟨hl.trans hx.1,hx.2.trans hr⟩
 theorem solving_curve (c : n.ChargeData) (rate : ℝ)
    (hrate : rate ≤ n.endpointExpression-(D.blocks.totalMass:ℝ)*n.delta) :
    ∃ (x : ℝ) (C : Curve (ep D)), C.pt=resolve D x ∧ AllowedContour D C.pt (C.Γ 0) ∧
      C.Solves n.rho 1 (countError D) ∧ rate ≤ C.D ∧
      C.D=n.endpointExpression-(D.blocks.totalMass:ℝ)*n.delta := by
  have hrate' : rate ≤ (n.physicalData c).endpointValue-(D.blocks.totalMass:ℝ)*n.delta := by
    rwa [n.endpointValue_eq c]
  obtain ⟨x,C,hpt,hΓ,hS,hD,hE⟩ := Banded.solving_curve (n.physicalData c) n.rho rate n.delta
    n.toNumbersAlgebra.J_negative n.loss_pos (fun i x hx => n.physical_probe_bound x (n.common_intervals i hx)) hrate'
  exact ⟨x,C,hpt,hΓ,hS,hD,by simpa only [n.endpointValue_eq c] using hE⟩

#print axioms endpointValue_eq
#print axioms solving_curve
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
