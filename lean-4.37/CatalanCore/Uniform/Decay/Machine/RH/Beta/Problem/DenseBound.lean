module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.OffRealExtension

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Bornology
open Asymptotics

theorem eventually_norm_le_cobounded_of_offReal {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {C : ℝ} (hbound : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), ‖f z‖ ≤ C * ‖g z‖) :
    ∀ᶠ z : ℂ in cobounded ℂ, ‖f z‖ ≤ C * ‖g z‖ := by
  simp only [eventually_inf_principal] at hbound
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hbound
  change ∀ w : ℂ, R ≤ ‖w‖ → w.im ≠ 0 → ‖f w‖ ≤ C * ‖g w‖ at hR
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (R + 1))] with z hz
  have hnear : ∀ᶠ w : ℂ in 𝓝 z, R ≤ ‖w‖ := by
    have hh : R < ‖z‖ := by linarith
    exact (continuous_norm.continuousAt.eventually (isOpen_Ioi.eventually_mem hh)).mono (fun w hw => hw.le)
  haveI : NeBot (𝓝 z ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_offReal z)
  have hB : ∀ᶠ w : ℂ in (𝓝 z ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), ‖f w‖ ≤ C * ‖g w‖ := by
    simp only [eventually_inf_principal]
    filter_upwards [hnear] with w hw
    exact hR w hw
  exact le_of_tendsto_of_tendsto (hf.norm.continuousAt.tendsto.mono_left inf_le_left)
    ((hg.norm.const_mul C).continuousAt.tendsto.mono_left inf_le_left) hB

theorem isLittleO_cobounded_of_offReal {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : f =o[cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}] g) : f =o[cobounded ℂ] g := by
  apply isLittleO_iff.mpr
  intro c hc
  exact eventually_norm_le_cobounded_of_offReal hf hg (h.bound hc)

#print axioms eventually_norm_le_cobounded_of_offReal

end CatalanCore.Uniform.Decay.Machine.RH.Beta
