module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientBranch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientPerturb
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Set Filter Topology

 theorem blockValue_continuous_t (L : Layout) (b : Block) (x : Fin L.parameterCount→ℝ) :
    Continuous (blockValue L b x) := by
  change Continuous (fun t=>blockValue L b x t)
  simpa only [Function.comp_def,id_eq] using (blockValue_continuous L b).comp (continuous_const.prodMk continuous_id)

 theorem blockValue_continuous_parameters (L : Layout) (b : Block) (t : ℝ) :
    Continuous (fun x=>blockValue L b x t) := by
  simpa only [Function.comp_def,id_eq] using (blockValue_continuous L b).comp (continuous_id.prodMk continuous_const)

 theorem exists_norm_lower {g : ℝ→ℂ} (hc : ContinuousOn g (Icc 0 1))
    (hn : ∀t∈Icc (0 : ℝ) 1,g t≠0) : ∃c>0,∀t∈Icc (0 : ℝ) 1,c≤‖g t‖ := by
  exact isCompact_Icc.exists_forall_le' hc.norm (fun t ht=>norm_pos_iff.mpr (hn t ht))

 theorem exists_norm_upper {g : ℝ→ℂ} (hc : ContinuousOn g (Icc 0 1)) :
    ∃c>0,∀t∈Icc (0 : ℝ) 1,‖g t‖≤c := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0,by constructor <;> norm_num⟩) hc.norm
  exact ⟨‖g t‖+1,by positivity,fun s hs=>(hm hs).trans (by linarith)⟩

/-- Every small coefficient perturbation is uniformly small for all path positions. -/
theorem uniform_block_changes (L : Layout) (b : Block) (x : Fin L.parameterCount→ℝ) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠu in 𝓝 x,∀t∈Icc (0 : ℝ) 1,‖blockValue L b u t-blockValue L b x t‖<ε := by
  have hc : Continuous (fun u : Fin L.parameterCount→ℝ=>2*(L.count b : ℝ)*‖u-x‖) := by fun_prop
  have ht : Tendsto (fun u : Fin L.parameterCount→ℝ=>2*(L.count b : ℝ)*‖u-x‖) (𝓝 x) (𝓝 0) := by
    simpa using hc.tendsto x
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with u hu
  intro t ht
  exact lt_of_le_of_lt (blockValue_difference_bound L b u x t ht) hu

 theorem sqrt_ratio_lower {z : ℂ} (hz : ‖z-1‖<1/2) :
    0<z.re ∧ (1/2 : ℝ)≤‖Complex.sqrt z‖ := by
  have hre := (abs_le.mp (Complex.abs_re_le_norm (z-1))).1
  simp only [Complex.sub_re,Complex.one_re] at hre
  have hn := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one,norm_sub_rev] at hn
  have hs : ‖Complex.sqrt z‖^2=‖z‖ := by
    rw [← norm_pow]
    congr 1
    simp [Complex.sqrt]
  exact ⟨by linarith,by nlinarith [norm_nonneg (Complex.sqrt z)]⟩

/-- The nearby branch is obtained by multiplying the candidate branch by a
principal square root whose argument stays in the right half-plane. -/
theorem uniform_radical_ratio (L : Layout) (M : ℚ×ℚ) (x : Fin L.parameterCount→ℝ) (y : ℝ→ℂ)
    (h : Regular L M x y) :
    ∀ᶠu in 𝓝 x,∀t∈Icc (0 : ℝ) 1,
      0<(blockValue L .radicand u t/blockValue L .radicand x t).re ∧
      (1/2 : ℝ)≤‖Complex.sqrt (blockValue L .radicand u t/blockValue L .radicand x t)‖ := by
  have hR : ∀t∈Icc (0 : ℝ) 1,blockValue L .radicand x t≠0 := by
    intro t ht
    rw [← h.square t ht]
    exact mul_ne_zero (pow_ne_zero 2 h.normalizer_ne) (pow_ne_zero 2 (h.nonzero t ht))
  obtain ⟨c,hc,hcR⟩ := exists_norm_lower (blockValue_continuous_t L .radicand x).continuousOn hR
  filter_upwards [uniform_block_changes L .radicand x (c/2) (half_pos hc)] with u hu
  intro t ht
  apply sqrt_ratio_lower
  rw [div_sub_one (hR t ht),norm_div]
  apply (div_lt_iff₀ (norm_pos_iff.mpr (hR t ht))).mpr
  have hchange := hu t ht
  have hlower := hcR t ht
  linarith

end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients

