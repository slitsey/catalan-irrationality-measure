module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleCarrier

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy
open scoped ComplexConjugate

 theorem simpleSystem_cauchy_assembly (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) (hj : j < -(p.g : ℝ))
    (z : ℂ) (hz : z ∉ (simpleSystem p H hj).supp) :
    (simpleSystem p H hj).T z = cauchyTransform (simpleCharge p H) z -
      cauchyTransform (pieceMeasure (Simple.nodePieces p)) z := by
  let x := simpleVertices p j
  have hx := simpleVertices_strictMono p hj
  have hzR : z ∉ (realChainSystem x hx simpleDensities).supp := by
    intro hh
    apply hz
    rw [simpleSystem_support]
    exact Or.inr hh
  have hp := chainPieces_kernel_integrable x hx simpleDensities simpleDensities hzR
  have hn := chainPieces_kernel_integrable x hx simpleDensities (fun i => -simpleDensities i) hzR
  have hreal := realChain_transform_signed_pieces x hx simpleDensities z hp hn
  rw [realChainSystem_transform,simple_chain_positive_measure,simple_chain_negative_measure] at hreal
  have hpi : Integrable (fun s : ℂ => (z-s)⁻¹) (pieceMeasure (Simple.sigmaPieces p j)) := by
    rw [←simple_chain_positive_measure p j]
    exact pieceMeasure_kernel_integrable _ z hp
  obtain ⟨K,hK,hchord⟩ := H.chord
  obtain ⟨b,A,hball⟩ := upperArc_exists_ball H.arc.gamma_measurable H.arc.gamma_continuous hchord
  haveI := finite_of_ballMajA hball
  haveI := finite_of_ballMajA (ballMajA_conjugate hball)
  have hu : Integrable (fun s : ℂ => (z-s)⁻¹) (Energy.upperArc H.arc.gamma H.arc.a H.arc.b) :=
    cauchy_kernel_integrable (simpleSystem p H hj).isClosed_supp (simpleSystem_upperArc_carrier p H hj) hz
  have hl : Integrable (fun s : ℂ => (z-s)⁻¹) ((Energy.upperArc H.arc.gamma H.arc.a H.arc.b).map conj) :=
    cauchy_kernel_integrable (simpleSystem p H hj).isClosed_supp (simpleSystem_reflectedArc_carrier p H hj) hz
  have hsum : cauchyTransform (simpleCharge p H) z =
      cauchyTransform (Energy.upperArc H.arc.gamma H.arc.a H.arc.b) z +
      cauchyTransform ((Energy.upperArc H.arc.gamma H.arc.a H.arc.b).map conj) z +
      cauchyTransform (pieceMeasure (Simple.sigmaPieces p j)) z := by
    rw [simpleCharge,Energy.arcPair,cauchyTransform_add _ _ z (hu.add_measure hl) hpi,
      cauchyTransform_add _ _ z hu hl]
  change (physicalSystem _ _ _ _ _ _ _ _ _).T z = _
  rw [physicalSystem_transform,
    H.geometry.clocked.transform_eq_upperArc H.arc.gamma_measurable H.arc.le H.mass_clock.symm H.parameter_eq,
    H.geometry.clocked.reflected_transform_eq_upperArc H.arc.gamma_measurable H.arc.le H.mass_clock.symm H.parameter_eq,
    hreal,hsum]
  ring

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simpleSystem_cauchy_assembly
