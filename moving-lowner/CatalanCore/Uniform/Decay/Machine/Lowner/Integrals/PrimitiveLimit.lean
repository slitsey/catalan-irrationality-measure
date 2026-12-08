module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Set Filter Topology MeasureTheory

/-- A regular pullback differential determines the actual primitive's endpoint
limit; no infinity field value is supplied as a hypothesis. -/
theorem regular_primitive_endpoint_limit {G F : ℝ→ℂ}
    (hG : ContinuousOn G (Ico 0 1)) (hG0 : G 0=0)
    (hD : ∀t∈Ioo (0 : ℝ) 1,HasDerivAt G (F t) t)
    (hF : ContinuousOn F (Icc 0 1)) :
    Tendsto G (𝓝[<] (1 : ℝ)) (𝓝 (∫t in Ioo (0 : ℝ) 1,F t)) := by
  have he (t : ℝ) (ht : t∈Ioo (0 : ℝ) 1) : G t=∫s in (0 : ℝ)..t,F s := by
    have hsub : Icc (0 : ℝ) t⊆Ico 0 1 := by intro s hs; exact ⟨hs.1,lt_of_le_of_lt hs.2 ht.2⟩
    have hsub' : Icc (0 : ℝ) t⊆Icc 0 1 := by intro s hs; exact ⟨hs.1,le_trans hs.2 ht.2.le⟩
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le (hG.mono hsub)
      (fun s hs=>hD s ⟨hs.1,lt_trans hs.2 ht.2⟩)
      ((hF.mono hsub').intervalIntegrable_of_Icc ht.1.le)
    simpa only [hG0,sub_zero] using hh.symm
  have hc : ContinuousOn (fun t=>∫s in (0 : ℝ)..t,F s) (Icc 0 1) := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ)≤1)] using
      intervalIntegral.continuousOn_primitive_interval' (hF.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ)≤1))
        (show (0 : ℝ)∈uIcc 0 1 from left_mem_uIcc)
  have hi : Tendsto (fun t : ℝ=>t) (𝓝[<] (1 : ℝ)) (𝓝[Icc 0 1] (1 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ)<1 by norm_num)] with t ht
    exact Ioo_subset_Icc_self ht
  have hct : Tendsto (fun t=>∫s in (0 : ℝ)..t,F s) (𝓝[Icc 0 1] (1 : ℝ)) (𝓝 (∫s in (0 : ℝ)..1,F s)) :=
    hc 1 (show (1 : ℝ)∈Icc 0 1 by constructor <;> norm_num)
  have hl := hct.comp hi
  have hl' : Tendsto (fun t=>∫s in (0 : ℝ)..t,F s) (𝓝[<] (1 : ℝ))
      (𝓝 (∫t in Ioo (0 : ℝ) 1,F t)) := by
    simpa only [Function.comp_def,intervalIntegral.integral_of_le (by norm_num : (0 : ℝ)≤1),integral_Ioc_eq_integral_Ioo] using hl
  apply hl'.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ)<1 by norm_num)] with t ht
  exact (he t ht).symm

#print axioms regular_primitive_endpoint_limit
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
