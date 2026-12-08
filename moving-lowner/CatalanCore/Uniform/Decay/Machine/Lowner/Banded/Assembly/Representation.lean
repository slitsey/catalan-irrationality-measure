module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Cauchy
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Nodes
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class CatalanCore.Decay.ComplexEnergy
open LownerSheet

/-- The analytic seam supplied by the Cover arc and real-axis systems.
Neither a Cauchy representation nor a mass identity is assumed. -/
structure AnalyticData (D : ClassDRationalDesign) {ι : Type} [Fintype ι]
    (S : LegSystem ι) (μ : Measure ℂ) (G : ℂ → ℂ) where
  b : ℝ
  A : ℝ
  ball : BallMajA μ b A 1
  carrier : ∀ᵐ z ∂μ, z ∈ S.supp
  nodes_carrier : ∀ᵐ z ∂D.nodeMeasure, z ∈ S.supp
  transform : ∀ z ∉ S.supp, S.T z=cauchyTransform μ z-cauchyTransform D.nodeMeasure z
  holomorphic : DifferentiableOn ℂ G S.suppᶜ
  jump : ∀ i (t : ℝ), t ∈ Ioo (0:ℝ) 1 → GJump (S.L i) (S.h i) G t
  end_growth : ∀ a ∈ S.Sg, EndGrowth S G a

namespace AnalyticData
variable {D : ClassDRationalDesign} {ι : Type} [Fintype ι] {S : LegSystem ι}
  {μ : Measure ℂ} {G : ℂ → ℂ} (data : AnalyticData D S μ G)

include data in
theorem representation
    (h0 : Tendsto G (cocompact ℂ) (𝓝 0))
    (hinf : Tendsto (fun z => z*G z) (cocompact ℂ) (𝓝 0)) :
    (∀ z ∉ S.supp, G z=cauchyTransform μ z-cauchyTransform D.nodeMeasure z) ∧
      μ.real univ=(D.blocks.totalMass:ℝ) := by
  haveI := SolvesAux.finite_of_ball data.ball
  obtain ⟨b,B,hB⟩ := SolvesAux.nodes_ball D
  haveI := SolvesAux.finite_of_ball hB
  obtain ⟨R,hR⟩ := S.isCompact_supp.isBounded.exists_norm_le
  have hm := charge_representation S μ D.nodeMeasure
    (data.carrier.mono (fun z hz => hR z hz))
    (data.nodes_carrier.mono (fun z hz => hR z hz)) data.transform
    data.holomorphic data.jump data.end_growth h0 hinf
  exact ⟨hm.1,hm.2.trans (SolvesAux.nodes_mass D)⟩
end AnalyticData
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.AnalyticData.representation


