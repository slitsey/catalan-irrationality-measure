module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityValues
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux Integrals Integrals.InfinityFactors

theorem infinity_path_ratio_tendsto (m : ℕ) (hm : 0 < m) :
    Tendsto (fun t => betaTime m t/compactDen m t) (𝓝[<] (1 : ℝ)) atTop := by
  have ht : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have hd : Tendsto (compactDen m) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · convert (compactDen_continuous m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1
      simp [compactDen,betaTime_one m hm]
    · filter_upwards [ht] with t ht
      exact compactDen_pos m (Ioo_subset_Icc_self ht) ht.2.ne
  have hi := tendsto_inv_nhdsGT_zero.comp hd
  apply tendsto_atTop.2
  intro b
  filter_upwards [ht,hi.eventually (eventually_ge_atTop (b+1))] with t ht hi
  have he : betaTime m t/compactDen m t = (compactDen m t)⁻¹-1 := by
    have hn := ne_of_gt (compactDen_pos m (Ioo_subset_Icc_self ht) ht.2.ne)
    unfold compactDen at *
    field_simp
    <;> ring
  rw [he]
  change b+1 ≤ (compactDen m t)⁻¹ at hi
  linarith

theorem coverLift_re_lower (ξ η s : ℝ) (hη : 0 < η) (hs : 0 ≤ s) :
    s/η ≤ (coverLift ξ η (upperTip ξ η+(s : ℂ))).re := by
  have hsr : Complex.sqrt ((s : ℂ)) = (Real.sqrt s : ℂ) := sqrt_real_nonneg s hs
  have hr : 0 ≤ (Complex.sqrt (upperTip ξ η+(s : ℂ)-lowerTip ξ η)).re := by
    rw [Complex.sqrt_eq_real_add_ite]
    split_ifs <;> simpa using Real.sqrt_nonneg
      ((‖upperTip ξ η+(s : ℂ)-lowerTip ξ η‖+(upperTip ξ η+(s : ℂ)-lowerTip ξ η).re)/2)
  have hv : (liftedRadical ξ η (upperTip ξ η+(s : ℂ))).re ≥ 0 := by
    rw [liftedRadical,add_sub_cancel_left,hsr,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hr
  simp only [coverLift,Complex.div_ofReal_re,Complex.add_re,Complex.sub_re,
    upperTip,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  dsimp only [upperTip] at hv
  exact (div_le_div_iff_of_pos_right hη).mpr (by linarith)

theorem deck_infinity_path_tendsto (g : InfinityFactors) (hg : g.Valid)
    (m : ℕ) (hm : 0 < m) :
    Tendsto (fun t => deck (g.liftedPath m t)) (𝓝[<] (1 : ℝ)) (𝓝[upper] (0 : ℂ)) := by
  have ht : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hn : Tendsto (fun t => ‖g.liftedPath m t‖) (𝓝[<] (1 : ℝ)) atTop := by
    apply tendsto_atTop_mono' _ _ ((infinity_path_ratio_tendsto m hm).atTop_div_const hg.eta_pos)
    filter_upwards [ht] with t ht
    have hd := compactDen_pos m (Ioo_subset_Icc_self ht) ht.2.ne
    have hs := div_nonneg (betaTime_mem_Icc m hm (Ioo_subset_Icc_self ht)).1 hd.le
    have hb := coverLift_re_lower g.ξ g.η _ hg.eta_pos hs
    rw [← path_eq g m (ne_of_gt hd)] at hb
    exact hb.trans (Complex.re_le_norm _)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [deck,norm_neg,norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  · filter_upwards [ht] with t ht
    exact deck_mem_upper (hg.liftedPath_upper m ⟨ht.1.le,ht.2⟩)

#print axioms deck_infinity_path_tendsto

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
