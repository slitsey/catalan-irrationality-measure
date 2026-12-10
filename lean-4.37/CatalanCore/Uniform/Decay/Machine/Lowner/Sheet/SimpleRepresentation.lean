module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleCauchy
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleExterior
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleEnds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleAnalytic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ChargeRepresentation

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy

noncomputable def simpleField (p : Simple.Parameters) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j) : ℂ → ℂ :=
  reflectedField (physicalTheta H.geometry.leg v.xi v.eta j (Trace.phase v.xi v.eta p.charges))

 theorem simpleNodes_ball (p : Simple.Parameters) :
    ∃ b A : ℝ, BallMajA (pieceMeasure (Simple.nodePieces p)) b A 1 :=
  SolvesAux.list_piece_ball _ (by
    intro q hq
    simp only [Simple.nodePieces,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl <;> norm_num)

 theorem simple_charge_representation (p : Simple.Parameters) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j) (hj : j < -(p.g : ℝ))
    (A : SimpleAnalyticData p v j)
    (h0 : Tendsto (simpleField p v H) (cocompact ℂ) (𝓝 0))
    (hinf : Tendsto (fun z => z*simpleField p v H z) (cocompact ℂ) (𝓝 0)) :
    (∀ z ∉ (simpleSystem p H hj).supp, simpleField p v H z = cauchyTransform (simpleCharge p H) z -
      cauchyTransform (pieceMeasure (Simple.nodePieces p)) z) ∧
      (simpleCharge p H).real univ = (pieceMeasure (Simple.nodePieces p)).real univ := by
  obtain ⟨bσ,Aσ,hσ⟩ := simpleCharge_ball p H
  obtain ⟨bn,An,hn⟩ := simpleNodes_ball p
  haveI := finite_of_ballMajA hσ
  haveI := finite_of_ballMajA hn
  let S := simpleSystem p H hj
  obtain ⟨R,hR⟩ := S.isCompact_supp.isBounded.exists_norm_le
  have hσR : ∀ᵐ z ∂simpleCharge p H, ‖z‖ ≤ R :=
    (simpleSystem_charge_carrier p H hj).mono (fun z hz => hR z hz)
  have hnR : ∀ᵐ z ∂pieceMeasure (Simple.nodePieces p), ‖z‖ ≤ R :=
    (simpleSystem_node_carrier p H hj).mono (fun z hz => hR z hz)
  have hG : DifferentiableOn ℂ (simpleField p v H) S.suppᶜ :=
    simpleSystem_field_hol p H hj A.phase_hol A.phase_odd
  exact charge_representation S (simpleCharge p H) (pieceMeasure (Simple.nodePieces p)) hσR hnR
    (simpleSystem_cauchy_assembly p H hj) hG
    (simpleSystem_jumps p H hj A.phase_hol A.phase_odd A.W_hol.continuousOn A.W_odd A.W_deriv A.W_raw A.W_raw_im)
    (fun a ha => simpleSystem_endGrowth p H hj hG.continuousOn a) h0 hinf

 theorem simple_charge_mass (p : Simple.Parameters) (D : ClassDRationalDesign) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j) (hj : j < -(p.g : ℝ))
    (hd : Simple.DesignData p D) (A : SimpleAnalyticData p v j)
    (h0 : Tendsto (simpleField p v H) (cocompact ℂ) (𝓝 0))
    (hinf : Tendsto (fun z => z*simpleField p v H z) (cocompact ℂ) (𝓝 0)) :
    (simpleCharge p H).real univ = (D.blocks.totalMass : ℝ) := by
  rw [(simple_charge_representation p v H hj A h0 hinf).2,←hd.nodes]
  exact SolvesAux.nodes_mass D

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simple_charge_representation
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simple_charge_mass
