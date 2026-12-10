module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleSystem
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.MeasureCarrier

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open scoped ComplexConjugate

 theorem pieceMeasure_ae_mem (ps : List Piece) {K : Set ℂ}
    (h : ∀ p ∈ ps, ∀ᵐ z ∂intervalPieceMeasure p, z ∈ K) : ∀ᵐ z ∂pieceMeasure ps, z ∈ K := by
  induction ps with
  | nil => simp [pieceMeasure]
  | cons p ps ih =>
    exact ae_add_measure_iff.mpr ⟨h p (by simp),ih (fun q hq => h q (by simp [hq]))⟩

 theorem chainPieces_ae_carrier {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (d e : Fin n → ℝ) :
    ∀ᵐ z ∂pieceMeasure (chainPieces x e), z ∈ (realChainSystem x hx d).supp := by
  apply pieceMeasure_ae_mem
  rw [chainPieces,List.forall_mem_ofFn_iff]
  intro i
  exact realChain_interval_carrier x hx d i (max (e i) 0)

 theorem simpleSystem_upperArc_carrier (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) (hj : j < -(p.g : ℝ)) :
    ∀ᵐ z ∂Energy.upperArc H.arc.gamma H.arc.a H.arc.b, z ∈ (simpleSystem p H hj).supp := by
  apply (H.geometry.clocked.upperArc_ae_carrier H.arc.gamma_measurable H.mass_clock.symm H.parameter_eq).mono
  intro z hz
  rw [simpleSystem_support]
  exact Or.inl (Or.inl hz)

 theorem simpleSystem_reflectedArc_carrier (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) (hj : j < -(p.g : ℝ)) :
    ∀ᵐ z ∂(Energy.upperArc H.arc.gamma H.arc.a H.arc.b).map conj, z ∈ (simpleSystem p H hj).supp := by
  apply (ae_map_iff Complex.continuous_conj.measurable.aemeasurable (simpleSystem p H hj).isClosed_supp.measurableSet).mpr
  apply (H.geometry.clocked.upperArc_ae_carrier H.arc.gamma_measurable H.mass_clock.symm H.parameter_eq).mono
  intro z hz
  change conj z ∈ (simpleSystem p H hj).supp
  rw [simpleSystem_support]
  apply Or.inl; apply Or.inr
  rw [reflectLeg_range]
  exact ⟨z,hz,rfl⟩

 theorem simpleSystem_positiveReal_carrier (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) (hj : j < -(p.g : ℝ)) :
    ∀ᵐ z ∂pieceMeasure (Simple.sigmaPieces p j), z ∈ (simpleSystem p H hj).supp := by
  rw [←simple_chain_positive_measure p j]
  apply (chainPieces_ae_carrier (simpleVertices p j) (simpleVertices_strictMono p hj) simpleDensities simpleDensities).mono
  intro z hz
  rw [simpleSystem_support]
  exact Or.inr hz

 theorem simpleSystem_node_carrier (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) (hj : j < -(p.g : ℝ)) :
    ∀ᵐ z ∂pieceMeasure (Simple.nodePieces p), z ∈ (simpleSystem p H hj).supp := by
  rw [←simple_chain_negative_measure p j]
  apply (chainPieces_ae_carrier (simpleVertices p j) (simpleVertices_strictMono p hj) simpleDensities (fun i => -simpleDensities i)).mono
  intro z hz
  rw [simpleSystem_support]
  exact Or.inr hz

 theorem simpleSystem_charge_carrier (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) (hj : j < -(p.g : ℝ)) :
    ∀ᵐ z ∂simpleCharge p H, z ∈ (simpleSystem p H hj).supp := by
  exact ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr
    ⟨simpleSystem_upperArc_carrier p H hj,simpleSystem_reflectedArc_carrier p H hj⟩,
    simpleSystem_positiveReal_carrier p H hj⟩

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simpleSystem_charge_carrier
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simpleSystem_node_carrier
