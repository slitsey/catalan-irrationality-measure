module

public import CatalanCore.Uniform.Decay.Machine.Lowner.ChargeField.Representation
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ClockMeasure

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology

/-- Apply the jump theorem directly to the actual particle and node measures.
The transform assembly is algebraic; neither measure must be a Jordan part. -/
theorem charge_representation {ι : Type} [Fintype ι] (S : LegSystem ι)
    (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Rμ Rν : ℝ} (hμR : ∀ᵐ s ∂μ, ‖s‖ ≤ Rμ) (hνR : ∀ᵐ s ∂ν, ‖s‖ ≤ Rν)
    (hassembly : ∀ z ∉ S.supp, S.T z = cauchyTransform μ z - cauchyTransform ν z)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G S.suppᶜ)
    (hJ : ∀ i (t : ℝ), t ∈ Ioo (0 : ℝ) 1 → GJump (S.L i) (S.h i) G t)
    (hend : ∀ a ∈ S.Sg, EndGrowth S G a)
    (hG0 : Tendsto G (cocompact ℂ) (𝓝 0))
    (hinf : Tendsto (fun z => z * G z) (cocompact ℂ) (𝓝 0)) :
    (∀ z ∉ S.supp, G z = cauchyTransform μ z - cauchyTransform ν z) ∧
      μ.real univ = ν.real univ := by
  obtain ⟨F, hF, hFE⟩ := S.exists_entire hG hJ hend
  have hFlim : Tendsto F (cocompact ℂ) (𝓝 0) := by
    have he : Tendsto (fun z => G z - (cauchyTransform μ z - cauchyTransform ν z))
        (cocompact ℂ) (𝓝 0) := by
      simpa using hG0.sub ((cauchyTransform_tendsto_zero μ hμR).sub (cauchyTransform_tendsto_zero ν hνR))
    apply he.congr'
    filter_upwards [S.isCompact_supp.compl_mem_cocompact] with z hz
    rw [hFE z hz, hassembly z hz]
  have hrep : ∀ z ∉ S.supp, G z = cauchyTransform μ z - cauchyTransform ν z := by
    intro z hz
    have he := hFE z hz
    rw [hF.apply_eq_of_tendsto_cocompact z hFlim] at he
    exact (sub_eq_zero.mp he.symm).trans (hassembly z hz)
  refine ⟨hrep, ?_⟩
  have hm : Tendsto (fun z => z * G z) (cocompact ℂ)
      (𝓝 (((μ.real univ : ℝ) : ℂ) - ((ν.real univ : ℝ) : ℂ))) := by
    apply ((tendsto_mul_cauchyTransform μ hμR).sub (tendsto_mul_cauchyTransform ν hνR)).congr'
    filter_upwards [S.isCompact_supp.compl_mem_cocompact] with z hz
    rw [hrep z hz, mul_sub]
  have he := congrArg Complex.re (tendsto_nhds_unique hm hinf)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at he
  exact sub_eq_zero.mp he

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.charge_representation
