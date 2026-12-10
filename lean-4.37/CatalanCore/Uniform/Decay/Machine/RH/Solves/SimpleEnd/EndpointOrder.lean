module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.NormalizedCore
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ModelCore

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Asymptotics
open scoped Matrix.Norms.Operator

theorem coordinate_cpow_order {f : ℂ → ℂ} {e : ℂ}
    (hf : AnalyticAt ℂ f e) (hfe : f e = 0) (hdf : deriv f e ≠ 0) (p : ℝ) :
    (fun z => f z ^ (p : ℂ)) =O[𝓝 e] (fun z => ‖z-e‖ ^ p) := by
  have ht : Tendsto (fun z : ℂ => (z,e)) (𝓝 e) (𝓝 (e,e)) := by
    have hi : ContinuousAt (fun z : ℂ => z) e := continuousAt_id
    have hc : ContinuousAt (fun _ : ℂ => e) e := continuousAt_const
    exact (hi.prodMk hc).tendsto
  have hθ : (fun z => f z) =Θ[𝓝 e] (fun z => z-e) := by
    simpa only [Function.comp_def, hfe, sub_zero] using (hf.hasStrictDerivAt.isTheta_sub hdf).comp_tendsto ht
  have hn : (fun z => ‖f z‖) =Θ[𝓝 e] (fun z => ‖z-e‖) := hθ.norm_left.norm_right
  have hp : (fun z => ‖f z‖ ^ p) =Θ[𝓝 e] (fun z => ‖z-e‖ ^ p) :=
    hn.rpow (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall (fun _ => norm_nonneg _))
  have hpc : (fun z => f z ^ (p : ℂ)) =Θ[𝓝 e] (fun z => ‖z-e‖ ^ p) := by
    apply IsTheta.of_norm_left
    simpa only [Complex.norm_cpow_real] using hp
  exact hpc.isBigO

theorem coordinate_quarter_order {f : ℂ → ℂ} {e : ℂ}
    (hf : AnalyticAt ℂ f e) (hfe : f e = 0) (hdf : deriv f e ≠ 0) :
    (fun z => f z ^ (1/4 : ℂ)) =O[𝓝 e] (fun z => ‖z-e‖ ^ (-1/4 : ℝ)) := by
  have hpow : (fun x : ℝ => x ^ (1/4 : ℝ)) =O[𝓝[≥] 0]
      (fun x => x ^ (-1/4 : ℝ)) :=
    IsBigO.rpow_rpow_nhdsGE_zero_of_le (by norm_num) (by norm_num)
  have ht : Tendsto (fun z : ℂ => ‖z-e‖) (𝓝 e) (𝓝[≥] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun z : ℂ => ‖z-e‖) := (continuous_id.sub continuous_const).norm
      simpa using hc.tendsto e
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
  have hfq := coordinate_cpow_order hf hfe hdf (1/4)
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hfq
  exact hfq.trans (hpow.comp_tendsto ht)

theorem quarterGauge_order {f : ℂ → ℂ} {e : ℂ}
    (hf : AnalyticAt ℂ f e) (hfe : f e = 0) (hdf : deriv f e ≠ 0) :
    (fun z => quarterGauge (f z)) =O[𝓝 e] (fun z => ‖z-e‖ ^ (-1/4 : ℝ)) := by
  obtain ⟨B, hb⟩ := (coordinate_cpow_order hf hfe hdf (-1/4)).bound
  obtain ⟨C, hc⟩ := (coordinate_quarter_order hf hfe hdf).bound
  let D : ℝ := max (max B C) 0
  have hD : 0 ≤ D := le_max_right _ _
  have hBD : B ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCD : C ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  apply IsBigO.of_bound D
  filter_upwards [hb, hc] with z hzB hzC
  rw [quarterGauge, Matrix.linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD (norm_nonneg _))).mpr
  intro a
  fin_cases a
  · have he : ‖f z ^ (-1/4 : ℂ)‖ ≤ B * ‖‖z-e‖ ^ (-1/4 : ℝ)‖ := by
      simpa only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat] using hzB
    exact le_trans he (mul_le_mul_of_nonneg_right hBD (norm_nonneg _))
  · exact le_trans hzC (mul_le_mul_of_nonneg_right hCD (norm_nonneg _))

theorem modelCore_order {f : ℂ → ℂ} {e : ℂ}
    (hf : AnalyticAt ℂ f e) (hfe : f e = 0) (hdf : deriv f e ≠ 0) :
    (fun z => modelCore (f z)) =O[𝓝 e] (fun z => ‖z-e‖ ^ (-1/4 : ℝ)) := by
  have hm : (fun z => modelCore (f z)) =O[𝓝 e] (fun z => quarterGauge (f z)) := by
    apply IsBigO.of_bound ‖AiryProof.normalization‖
    exact Eventually.of_forall (fun z => (norm_mul_le _ _).trans_eq (mul_comm _ _))
  exact hm.trans (quarterGauge_order hf hfe hdf)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
