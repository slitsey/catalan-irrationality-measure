module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Gap
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Deficit
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Ideal
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open CatalanCore.Decay.ComplexEnergy

/-- Physical U and its primitive are on the marked physical bank. The phase
is Im Theta_phys/pi and its primitive is Im W_phys/pi. All energy identities
are conclusions, never fields. The band list may be empty. -/
structure PhysicalData (D : ClassDRationalDesign) (L J : ℝ)
    (U V phase phasePrimitive : ℝ → ℝ) where
  charge : Measure ℂ
  b : ℝ
  A : ℝ
  ball : BallMajA charge b A 1
  mass : charge.real univ=(D.blocks.totalMass:ℝ)
  symmetric : charge.map (star : ℂ → ℂ)=charge
  supportSet : Set ℂ
  freeArc : FreeArcHypotheses (idealGap D charge L) J supportSet
  support : ∀ z ∈ charge.support, 0 < z.im → z ∈ supportSet
  zero : ∀ z ∈ supportSet, idealGap D charge L z=0
  boundary : ∀ x : ℝ, idealGap D charge L x ≤ 0
  real_trace : ∀ x : ℝ, idealGap D charge L x = -2*U x
  U_continuous : Continuous U
  V_derivative : ∀ x, HasDerivAt V (U x) x
  phase_measurable : Measurable phase
  arc : ArcData J (V J)
  realCharge : Measure ℂ
  realCharge_real : ∀ᵐ z ∂realCharge, z.im=0
  decomposition : charge=Energy.arcPair arc.gamma arc.a arc.b+realCharge
  arc_zero : ∀ᵐ z ∂Energy.arcPair arc.gamma arc.a arc.b, idealGap D charge L z=0
  gaps : List Piece
  bands : List Energy.BandBlock
  real_decomposition : realCharge+D.nodeMeasure=pieceMeasure gaps+bandsMeasure phase bands
  gaps_valid : ∀ B ∈ gaps, 0 ≤ B.w ∧ B.lo ≤ B.hi
  bands_valid : ∀ B ∈ bands, B.lo ≤ B.hi ∧ ContinuousOn phase (Icc B.lo B.hi) ∧
    ∀ x ∈ Icc B.lo B.hi, 0 ≤ B.base-phase x
  band_level : ∀ B ∈ bands, ∀ x ∈ uIcc B.lo B.hi, U x=B.level
  phase_primitive : ∀ B ∈ bands, ∀ x ∈ uIcc B.lo B.hi, HasDerivAt phasePrimitive (phase x) x

namespace PhysicalData
variable {D : ClassDRationalDesign} {L J : ℝ} {U V phase phasePrimitive : ℝ → ℝ}

noncomputable def endpointValue (P : PhysicalData D L J U V phase phasePrimitive) : ℝ :=
  Energy.finiteValue V phasePrimitive [J] (P.gaps.map Energy.toRealBlock) P.bands
    (endpointDeficit D V J)

/-- The actual charge energy is the finite endpoint formula, retaining the
phase-primitive terms on every occupied band. -/
 theorem ideal_rate (P : PhysicalData D L J U V phase phasePrimitive) :
    idealRate D P.charge L (endpointDeficit D V J)=P.endpointValue := by
  obtain ⟨bn,An,hn⟩ := SolvesAux.nodes_ball D
  have hσ := BallArcAux.enlarge P.ball (le_max_left P.b bn) (le_max_left P.A An)
  have hκ := BallArcAux.enlarge hn (le_max_right P.b bn) (le_max_right P.A An)
  letI := Energy.finite_of_ball P.ball
  letI := Energy.finite_of_ball hn
  have hfield (z : ℂ) : idealGap D P.charge L z=
      2*Real.pi*|z.im|-2*potC P.charge z+2*potC D.nodeMeasure z-2*L := by
    unfold idealGap chargeField
    ring
  have hGc : Continuous (fun x : ℝ => idealGap D P.charge L x) :=
    (SolvesAux.idealGap_continuous _ _ P.ball _).comp Complex.continuous_ofReal
  have hcombo : P.charge+D.nodeMeasure=Energy.arcPair P.arc.gamma P.arc.a P.arc.b+
      pieceMeasure P.gaps+bandsMeasure phase P.bands := by
    rw [P.decomposition,add_assoc,P.real_decomposition,←add_assoc]
  have hgap := gap_from_decomposition P.gaps P.bands hGc P.phase_measurable hcombo
    P.arc_zero P.gaps_valid P.bands_valid (fun _ _ _ _ => P.real_trace _) (fun _ _ _ _ => P.real_trace _)
  have hm := charge_moment P.ball P.arc P.decomposition P.realCharge_real
  have hmoment : Real.pi*(∫ z, |z.im| ∂P.charge) = -2*([J].map V).sum := by simpa using hm
  have he := Energy.finite_D (δ := 0) (dd := endpointDeficit D V J) [J] (P.gaps.map Energy.toRealBlock) P.bands
    hσ hκ P.mass (SolvesAux.nodes_mass D) (SolvesAux.nodes_real D) hfield hmoment hgap
    (fun _ _ => P.U_continuous.intervalIntegrable _ _)
    (fun _ _ x _ => P.V_derivative x)
    (fun _ _ => P.U_continuous.intervalIntegrable _ _)
    (fun B hB => (P.bands_valid B hB).2.1.intervalIntegrable_of_Icc (P.bands_valid B hB).1)
    (fun _ _ x _ => P.V_derivative x) P.phase_primitive P.band_level
  rw [Energy.idealRate_scalar _ _ _ _ P.ball]
  simpa only [endpointValue,mul_zero,sub_zero] using he
end PhysicalData
#print axioms PhysicalData.ideal_rate
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded


