module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology

theorem norm_mul_log_le (z : ℂ) :
    ‖z * Complex.log z‖ ≤ |‖z‖ * Real.log ‖z‖| + ‖z‖ * Real.pi := by
  rw [norm_mul]
  have hl : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
    calc
      _ ≤ |(Complex.log z).re| + |(Complex.log z).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |Real.log ‖z‖| + |Complex.arg z| := by rw [Complex.log_re, Complex.log_im]
      _ ≤ _ := add_le_add le_rfl (Complex.abs_arg_le_pi z)
  calc
    ‖z‖ * ‖Complex.log z‖ ≤ ‖z‖ * (|Real.log ‖z‖| + Real.pi) :=
      mul_le_mul_of_nonneg_left hl (norm_nonneg _)
    _ = _ := by rw [mul_add, abs_mul, abs_of_nonneg (norm_nonneg _)]

theorem tendsto_mul_log_zero :
    Tendsto (fun z : ℂ => z * Complex.log z) (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc : Continuous (fun z : ℂ => |‖z‖ * Real.log ‖z‖| + ‖z‖ * Real.pi) :=
    (Real.continuous_mul_log.comp continuous_norm).abs.add (continuous_norm.mul continuous_const)
  have ht : Tendsto (fun z : ℂ => |‖z‖ * Real.log ‖z‖| + ‖z‖ * Real.pi) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto (0 : ℂ)
  exact squeeze_zero (fun z => norm_nonneg _) norm_mul_log_le ht

theorem tendsto_sub_mul_log (a c : ℂ) :
    Tendsto (fun z : ℂ => (z - a) * Complex.log (c - z)) (𝓝 a) (𝓝 0) := by
  by_cases hca : c = a
  · subst c
    have hsub : Tendsto (fun z : ℂ => a - z) (𝓝 a) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds.sub tendsto_id :
        Tendsto (fun z : ℂ => a - z) (𝓝 a) (𝓝 (a - a)))
    have ht := tendsto_mul_log_zero.comp hsub
    have heq : (fun z : ℂ => (z - a) * Complex.log (a - z)) =
        fun z => -((a - z) * Complex.log (a - z)) := by funext z; ring
    rw [heq]
    simpa only [neg_zero, Function.comp_apply] using ht.neg
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hn : ‖c - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hca)
    have hncont : ContinuousAt (fun z : ℂ => ‖c - z‖) a := by fun_prop
    have hlog : ContinuousAt (fun z : ℂ => |Real.log ‖c - z‖| + Real.pi) a :=
      (hncont.log hn).abs.add continuousAt_const
    have ht : Tendsto (fun z : ℂ => ‖z - a‖ * (|Real.log ‖c - z‖| + Real.pi))
        (𝓝 a) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ => ‖z - a‖) := by fun_prop
      have hnlim : Tendsto (fun z : ℂ => ‖z - a‖) (𝓝 a) (𝓝 0) := by
        simpa using hc.tendsto a
      simpa only [zero_mul] using hnlim.mul hlog.tendsto
    apply squeeze_zero (fun z => norm_nonneg _) (fun z => ?_) ht
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      ‖Complex.log (c - z)‖ ≤ |(Complex.log (c - z)).re| + |(Complex.log (c - z)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = |Real.log ‖c - z‖| + |Complex.arg (c - z)| := by rw [Complex.log_re, Complex.log_im]
      _ ≤ _ := add_le_add le_rfl (Complex.abs_arg_le_pi _)

#print axioms tendsto_mul_log_zero
#print axioms tendsto_sub_mul_log

end CatalanCore.Uniform.Decay.Machine.RH.Beta
