module

public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set Asymptotics

/-- An inverse-square-root bound is small compared with a pole. -/
theorem half_power_isLittleO {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {e : ℂ} {A : ℝ}
    (hbound : ∀ᶠ z in 𝓝[≠] e, ‖f z‖ ≤ A * ‖z - e‖ ^ (-1 / 2 : ℝ)) :
    (fun z => f z - f e) =o[𝓝[≠] e] (fun z => (z - e)⁻¹) := by
  have ht : Tendsto (fun z : ℂ => ‖z - e‖) (𝓝[≠] e) (𝓝 0) := by
    simpa using ((continuousAt_id.sub continuousAt_const).norm.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun z : ℂ => ‖z - e‖) (𝓝[≠] e) (𝓝 ‖e - e‖))
  have hhalf : Tendsto (fun z : ℂ => ‖z - e‖ ^ (1 / 2 : ℝ)) (𝓝[≠] e) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using ((Real.continuous_rpow_const (q := (1 / 2 : ℝ)) (by norm_num)).tendsto 0).comp ht
  have hlim : Tendsto (fun z : ℂ => A * ‖z - e‖ ^ (1 / 2 : ℝ) + ‖f e‖ * ‖z - e‖)
      (𝓝[≠] e) (𝓝 0) := by simpa using (hhalf.const_mul A).add (ht.const_mul ‖f e‖)
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [hbound, hlim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with z hz hsmall hzne
  have hp : 0 < ‖z - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
  have hpow : ‖z - e‖ ^ (-1 / 2 : ℝ) * ‖z - e‖ = ‖z - e‖ ^ (1 / 2 : ℝ) := by
    calc
      _ = ‖z - e‖ ^ (-1 / 2 : ℝ) * ‖z - e‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖z - e‖ ^ ((-1 / 2 : ℝ) + 1) := (Real.rpow_add hp _ _).symm
      _ = _ := by norm_num
  rw [norm_inv, ← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ (A * ‖z - e‖ ^ (-1 / 2 : ℝ) + ‖f e‖) * ‖z - e‖ :=
      mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hz le_rfl)) hp.le
    _ = A * ‖z - e‖ ^ (1 / 2 : ℝ) + ‖f e‖ * ‖z - e‖ := by rw [add_mul, mul_assoc, hpow]
    _ ≤ ε := hsmall.le

/-- A holomorphic quotient with only inverse-square-root growth extends over the hard edge. -/
theorem removable_half_power {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {U : Set ℂ} {e : ℂ} (hU : U ∈ 𝓝 e)
    (hf : DifferentiableOn ℂ f (U \ {e})) {A : ℝ}
    (hbound : ∀ᶠ z in 𝓝[≠] e, ‖f z‖ ≤ A * ‖z - e‖ ^ (-1 / 2 : ℝ)) :
    ∃ G : ℂ → E, DifferentiableOn ℂ G U ∧ ∀ z, z ≠ e → G z = f z := by
  refine ⟨Function.update f e (limUnder (𝓝[≠] e) f),
    Complex.differentiableOn_update_limUnder_of_isLittleO hU hf (half_power_isLittleO hbound), ?_⟩
  intro z hz
  exact Function.update_of_ne hz _ _

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

