module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Representation
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Regular
public import CatalanCore.Uniform.Decay.Machine.Lowner.ChargeField.Potential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.VerticalFibers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class CatalanCore.Decay.ComplexEnergy
open LownerSheet

/-- Primitive data: differential and normalization, rather than an assumed
identity with the particle potential. -/
structure PrimitiveData {ι : Type} [Fintype ι] (S : LegSystem ι)
    (G : ℂ → ℂ) (u : ℂ → ℝ) (L : ℝ) where
  continuous : Continuous u
  reflection : ∀ z, u ((starRingEnd ℂ) z)=u z
  derivative : ∀ z : ℂ, 0<z.im → z ∉ S.supp → HasFDerivAt u
    (reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (-2*(G z+(Real.pi:ℂ)*I)))) z
  normalization : ∀ x : ℝ, Tendsto (fun y => u (LownerField.vertical x y)-2*Real.pi*y)
    atTop (𝓝 (-2*L))

namespace AnalyticData
variable {D : ClassDRationalDesign} {ι : Type} [Fintype ι] {S : LegSystem ι}
  {μ : Measure ℂ} {G : ℂ → ℂ} (data : AnalyticData D S μ G)

include data in
theorem potential_identity {u : ℂ → ℝ} {L : ℝ} (P : PrimitiveData S G u L)
    (hμref : μ.map (starRingEnd ℂ)=μ)
    (hνref : D.nodeMeasure.map (starRingEnd ℂ)=D.nodeMeasure)
    (h0 : Tendsto G (cocompact ℂ) (𝓝 0))
    (hinf : Tendsto (fun z => z*G z) (cocompact ℂ) (𝓝 0)) :
    ∀ z, u z=idealGap D μ L z := by
  haveI := SolvesAux.finite_of_ball data.ball
  obtain ⟨b,B,hB⟩ := SolvesAux.nodes_ball D
  haveI := SolvesAux.finite_of_ball hB
  obtain ⟨R,hR⟩ := S.isCompact_supp.isBounded.exists_norm_le
  have hμR : ∀ᵐ z ∂μ, ‖z‖≤max R 0 :=
    data.carrier.mono (fun z hz => (hR z hz).trans (le_max_left _ _))
  have hνR : ∀ᵐ z ∂D.nodeMeasure, ‖z‖≤max R 0 :=
    data.nodes_carrier.mono (fun z hz => (hR z hz).trans (le_max_left _ _))
  have rep := data.representation h0 hinf
  have hm : μ.real univ=D.nodeMeasure.real univ := rep.2.trans (SolvesAux.nodes_mass D).symm
  have he := LownerField.potential_of_derivative μ D.nodeMeasure S.isClosed_supp
    (le_max_right R 0) hμR hνR data.carrier data.nodes_carrier hm
    (BallMajA.continuous_potC data.ball) (BallMajA.continuous_potC hB)
    hμref hνref P.continuous P.reflection rep.1 P.derivative
    (legSystem_dense_vertical_countable S) P.normalization
  intro z
  rw [he z]
  change 2*Real.pi*|z.im|-2*(potC μ z-potC D.nodeMeasure z)-2*L= _
  unfold idealGap chargeField
  ring
end AnalyticData
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.AnalyticData.potential_identity



