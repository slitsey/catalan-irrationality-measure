module

public import CatalanCore.Uniform.Decay.Machine.Lowner.ChargeField.SignedLeg

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerField
open MeasureTheory Set Filter Topology

/-- The signed jump measure is represented by the physical branch; second-order decay forces zero mass. -/
theorem signed_cauchy_representation {ι : Type} [Fintype ι] (S : LegSystem ι)
    (hr : ∀ i, SignedRealDensity (S.h i)) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G S.suppᶜ)
    (hJ : ∀ i (t₀ : ℝ), t₀ ∈ Ioo (0 : ℝ) 1 → GJump (S.L i) (S.h i) G t₀)
    (hend : ∀ a ∈ S.Sg, EndGrowth S G a)
    (hG0 : Tendsto G (cocompact ℂ) (𝓝 0))
    (hinf : Tendsto (fun z => z * G z) (cocompact ℂ) (𝓝 0)) :
    (∀ z ∉ S.supp, G z = cauchyTransform S.μ z - cauchyTransform (negate S).μ z) ∧
      S.μ.real univ = (negate S).μ.real univ := by
  haveI := S.finite_μ
  haveI := (negate S).finite_μ
  obtain ⟨RPos, hRPos⟩ := S.ae_norm_le
  obtain ⟨RNeg, hRNeg⟩ := (negate S).ae_norm_le
  obtain ⟨F, hF, hFE⟩ := S.exists_entire hG hJ hend
  have hCPos := cauchyTransform_tendsto_zero S.μ hRPos
  have hCNeg := cauchyTransform_tendsto_zero (negate S).μ hRNeg
  have hFlim : Tendsto F (cocompact ℂ) (𝓝 0) := by
    have he : Tendsto (fun z => G z - (cauchyTransform S.μ z - cauchyTransform (negate S).μ z))
        (cocompact ℂ) (𝓝 0) := by simpa using hG0.sub (hCPos.sub hCNeg)
    apply he.congr'
    filter_upwards [S.isCompact_supp.compl_mem_cocompact] with z hz
    rw [hFE z hz, signed_system_transform S hr hz]
  have hrep : ∀ z ∉ S.supp, G z = cauchyTransform S.μ z - cauchyTransform (negate S).μ z := by
    intro z hz
    have hFz := hF.apply_eq_of_tendsto_cocompact z hFlim
    have he := hFE z hz
    rw [hFz] at he
    have hGT : G z = S.T z := sub_eq_zero.mp he.symm
    rw [hGT]
    exact (signed_system_transform S hr hz).symm
  refine ⟨hrep, ?_⟩
  have hmPos := tendsto_mul_cauchyTransform S.μ hRPos
  have hmNeg := tendsto_mul_cauchyTransform (negate S).μ hRNeg
  have hm : Tendsto (fun z => z * G z) (cocompact ℂ)
      (𝓝 (((S.μ.real univ : ℝ) : ℂ) - (((negate S).μ.real univ : ℝ) : ℂ))) := by
    apply (hmPos.sub hmNeg).congr'
    filter_upwards [S.isCompact_supp.compl_mem_cocompact] with z hz
    rw [hrep z hz, mul_sub]
  have he := congrArg Complex.re (tendsto_nhds_unique hm hinf)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at he
  exact sub_eq_zero.mp he

end CatalanCore.Uniform.Decay.Machine.LownerField
#print axioms CatalanCore.Uniform.Decay.Machine.LownerField.signed_cauchy_representation

