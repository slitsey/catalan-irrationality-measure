module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Infinity
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Quotient

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves
open Filter Topology Set Bornology Metric

/-- A holomorphic row vanishing at infinity decays at least as 1/z. -/
theorem norm_decay_at_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {U : Set ℂ} (hU : U ∈ cobounded ℂ)
    (hf : DifferentiableOn ℂ f U) (hzero : Tendsto f (cobounded ℂ) (𝓝 0)) :
    ∃ B > (0 : ℝ), ∀ᶠ z in cobounded ℂ, ‖f z‖ ≤ B * ‖z‖⁻¹ := by
  have hb : ∀ᶠ z in cobounded ℂ, ‖f z‖ ≤ 1 :=
    (hzero.norm.eventually (gt_mem_nhds (by simp : ‖(0 : E)‖ < (1 : ℝ)))).mono fun _ hz => hz.le
  let S : Set ℂ := U ∩ {z | ‖f z‖ ≤ 1}
  have hS : S ∈ cobounded ℂ := inter_mem hU hb
  obtain ⟨r, hr, hrS⟩ := LimitProof.exists_infty_radius hS
  have hinv : Tendsto (fun z : ℂ => ‖z⁻¹‖) (cobounded ℂ) (𝓝 0) := by
    simpa using (tendsto_inv₀_cobounded (α := ℂ)).norm
  refine ⟨1 / r, div_pos (by norm_num) hr, ?_⟩
  filter_upwards [hinv.eventually (gt_mem_nhds hr), LimitProof.eventually_ne_cobounded 0] with z hz hz0
  have hest := LimitProof.norm_sub_le_at_infty (U := S) (M := 1) hr
    (hf.mono inter_subset_left) hzero hrS ?_ hz0 hz
  · simpa using hest
  · intro w hw
    by_cases hw0 : w = 0
    · subst w
      simp only [LimitProof.inftyExtension_zero, sub_self, norm_zero]
      norm_num
    · rw [LimitProof.inftyExtension_eq hw0]
      simpa using (hrS w hw hw0).2

end CatalanCore.Uniform.Decay.Machine.RH.Solves


