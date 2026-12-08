module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleRepresentation
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.VerticalFibers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialDerivative
public import CatalanCore.Uniform.Decay.Machine.Lowner.ChargeField.Potential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Physical

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy
open scoped ComplexConjugate

 theorem simple_potential_identity (p : Simple.Parameters) (D : ClassDRationalDesign) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j) (hj : j < -(p.g : ℝ))
    (hd : Simple.DesignData p D) (A : SimpleAnalyticData p v j)
    (h0 : Tendsto (simpleField p v H) (cocompact ℂ) (𝓝 0))
    (hinf : Tendsto (fun z => z*simpleField p v H z) (cocompact ℂ) (𝓝 0))
    (hnorm : ∀ x : ℝ, Tendsto (fun y => reflectedPotential H.geometry.leg v.xi v.eta j
      (Trace.potential v.xi v.eta p.charges) (LownerField.vertical x y) - 2*Real.pi*y)
      atTop (𝓝 (-2*Primitive.L v.xi v.eta p.charges))) :
    ∀ z, reflectedPotential H.geometry.leg v.xi v.eta j (Trace.potential v.xi v.eta p.charges) z =
      idealGap D (simpleCharge p H) (Simple.level p v) z := by
  obtain ⟨bσ,Aσ,hσ⟩ := simpleCharge_ball p H
  obtain ⟨bn,An,hn⟩ := simpleNodes_ball p
  haveI := finite_of_ballMajA hσ
  haveI := finite_of_ballMajA hn
  let S := simpleSystem p H hj
  obtain ⟨R,hR⟩ := S.isCompact_supp.isBounded.exists_norm_le
  have hσK := simpleSystem_charge_carrier p H hj
  have hnK := simpleSystem_node_carrier p H hj
  have hσR : ∀ᵐ z ∂simpleCharge p H, ‖z‖ ≤ max R 0 :=
    hσK.mono (fun z hz => (hR z hz).trans (le_max_left _ _))
  have hnR : ∀ᵐ z ∂pieceMeasure (Simple.nodePieces p), ‖z‖ ≤ max R 0 :=
    hnK.mono (fun z hz => (hR z hz).trans (le_max_left _ _))
  obtain ⟨hrep,hmass⟩ := simple_charge_representation p v H hj A h0 hinf
  have hσc : Continuous (logPotential (simpleCharge p H)) := by
    change Continuous (potC (simpleCharge p H))
    exact CatalanCore.Uniform.Decay.Machine.BallMajA.continuous_potC hσ
  have hnc : Continuous (logPotential (pieceMeasure (Simple.nodePieces p))) := by
    change Continuous (potC (pieceMeasure (Simple.nodePieces p)))
    exact CatalanCore.Uniform.Decay.Machine.BallMajA.continuous_potC hn
  have he := LownerField.potential_of_derivative (simpleCharge p H) (pieceMeasure (Simple.nodePieces p))
    S.isClosed_supp (le_max_right R 0) hσR hnR hσK hnK hmass hσc hnc
    (simpleCharge_symmetric p H) (pieceMeasure_symmetric _)
    (simplePotential_continuous p v H A) (reflectedPotential_reflection _ _ _ _ _) hrep
    (fun z hi hz => by
      have hzL : z ∉ H.geometry.leg.range := by
        intro hh
        apply hz
        rw [simpleSystem_support]
        exact Or.inl (Or.inl hh)
      have hg : simpleField p v H z+(Real.pi : ℂ)*I =
          physicalTheta H.geometry.leg v.xi v.eta j (Trace.phase v.xi v.eta p.charges) z := by
        rw [simpleField,reflectedField_upper _ hi.le,sub_add_cancel]
      rw [hg]
      exact reflectedPotential_hasFDerivAt H.geometry.leg H.eta_pos H.geometry.tip H.junction A.W_deriv hi hzL)
    (legSystem_dense_vertical_countable S) hnorm
  intro z
  rw [he z]
  change 2*Real.pi*|z.im|-2*(potC (simpleCharge p H) z-potC (pieceMeasure (Simple.nodePieces p)) z)-
    2*Primitive.L v.xi v.eta p.charges = _
  rw [idealGap,chargeField,hd.nodes]
  dsimp only [Simple.level]
  ring

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simple_potential_identity
