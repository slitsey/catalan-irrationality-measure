module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.OffReal

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology

/-- The finite coefficient formula is entire in its first variable. -/
theorem kernel_differentiable_left (p : Beta.Tuple) (t k η : ℂ) :
    Differentiable ℂ (fun ξ => Beta.kernel p t k ξ η) := by
  unfold Beta.kernel
  fun_prop

/-- The Chebyshev coefficient formula is entire in its second variable. -/
theorem kernel_differentiable_right (p : Beta.Tuple) (t k ξ : ℂ) :
    Differentiable ℂ (fun η => Beta.kernel p t k ξ η) := by
  unfold Beta.kernel
  fun_prop

/-- Continuous bounds established off the real axis pass to every ordinary point. -/
theorem norm_bound_from_nonreal {f : ℂ → ℂ} {g : ℂ → ℝ} {z : ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (hb : ∀ᶠ w in 𝓝 z, w.im ≠ 0 → ‖f w‖ ≤ g w) : ‖f z‖ ≤ g z := by
  haveI : NeBot (𝓝 z ⊓ 𝓟 {w : ℂ | w.im ≠ 0}) :=
    mem_closure_iff_nhdsWithin_neBot.mp (Solves.dense_nonreal z)
  have hf' : Tendsto (fun w => ‖f w‖) (𝓝 z ⊓ 𝓟 {w : ℂ | w.im ≠ 0}) (𝓝 ‖f z‖) := hf.norm.mono_left inf_le_left
  have hg' : Tendsto g (𝓝 z ⊓ 𝓟 {w : ℂ | w.im ≠ 0}) (𝓝 (g z)) := hg.mono_left inf_le_left
  apply le_of_tendsto_of_tendsto hf' hg'
  filter_upwards [hb.filter_mono inf_le_left, (eventually_principal.mpr (by intro w hw; exact hw)).filter_mono inf_le_right] with w hw hi
  exact hw hi

/-- Off-real estimates for a continuous two-point numerator extend across both axes. -/
theorem two_point_bound_from_nonreal {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {f : ℂ → ℂ → ℂ} {a b : ℂ → ℝ}
    (hfleft : ∀ η ∈ V, ContinuousOn (fun ξ => f ξ η) U)
    (hfright : ∀ ξ ∈ U, ContinuousOn (f ξ) V)
    (ha : ContinuousOn a U) (hb : ContinuousOn b V)
    (h : ∀ ξ ∈ U, ξ.im ≠ 0 → ∀ η ∈ V, η.im ≠ 0 → ‖f ξ η‖ ≤ a ξ * b η) :
    ∀ ξ ∈ U, ∀ η ∈ V, ‖f ξ η‖ ≤ a ξ * b η := by
  intro ξ hξ η hη
  apply norm_bound_from_nonreal ((hfleft η hη).continuousAt (hU.mem_nhds hξ))
    ((ha.continuousAt (hU.mem_nhds hξ)).mul_const _)
  filter_upwards [hU.mem_nhds hξ] with x hx hxim
  apply norm_bound_from_nonreal ((hfright x hx).continuousAt (hV.mem_nhds hη))
    ((hb.continuousAt (hV.mem_nhds hη)).const_mul _)
  filter_upwards [hV.mem_nhds hη] with y hy hyim
  exact h x hx hxim y hy hyim

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

