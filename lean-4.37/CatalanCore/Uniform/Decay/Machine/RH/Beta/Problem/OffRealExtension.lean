module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs
public import CatalanCore.Uniform.Decay.Machine.ArcMorera
public import Mathlib.Topology.ExtendFrom

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set

theorem dense_offReal : Dense {z : ℂ | z.im ≠ 0} := by
  have heq : {z : ℂ | z.im ≠ 0} = Complex.im ⁻¹' ({0}ᶜ : Set ℝ) := by ext z; simp
  rw [heq, dense_iff_closure_eq, Complex.closure_preimage_im,
    (dense_compl_singleton (0 : ℝ)).closure_eq, preimage_univ]

theorem isOpen_offReal : IsOpen {z : ℂ | z.im ≠ 0} := by
  have heq : {z : ℂ | z.im ≠ 0} = Complex.im ⁻¹' ({0}ᶜ : Set ℝ) := by ext z; simp
  rw [heq]
  exact isOpen_compl_singleton.preimage Complex.continuous_im

theorem extendFrom_offReal_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | z.im ≠ 0})
    {z : ℂ} (hz : z.im ≠ 0) : extendFrom {z : ℂ | z.im ≠ 0} f z = f z :=
  extendFrom_extends hf.continuousOn z hz

theorem differentiableOn_offReal_extension_of_limits {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | z.im ≠ 0}) {U : Set ℂ} (hU : IsOpen U)
    (hboundary : ∀ x : ℝ, (x : ℂ) ∈ U → ∃ a : ℂ,
      Tendsto f (𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 a)) :
    DifferentiableOn ℂ (extendFrom {z : ℂ | z.im ≠ 0} f) U := by
  have hlim : ∀ z ∈ U, ∃ a : ℂ,
      Tendsto f (𝓝 z ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 a) := by
    intro z hz
    by_cases hi : z.im = 0
    · have heq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
      obtain ⟨a, ha⟩ := hboundary z.re (by rwa [← heq])
      exact ⟨a, by rwa [← heq] at ha⟩
    · exact ⟨f z, ((hf z hi).differentiableAt (isOpen_offReal.mem_nhds hi)).continuousAt.tendsto.mono_left inf_le_left⟩
  have hc : ContinuousOn (extendFrom {z : ℂ | z.im ≠ 0} f) U :=
    continuousOn_extendFrom (fun z _ => dense_offReal z) hlim
  apply CatalanCore.Uniform.Decay.Machine.differentiableOn_of_continuousOn_off_real hU hc
  have hd : DifferentiableOn ℂ (extendFrom {z : ℂ | z.im ≠ 0} f) {z | z.im ≠ 0} := by
    apply hf.congr
    intro z hz
    exact extendFrom_offReal_eq hf hz
  exact hd.mono (fun z hz => hz.2)

theorem tendsto_offReal_of_analytic_germ {f F : ℂ → ℂ} {x : ℝ}
    (hF : AnalyticAt ℂ F (x : ℂ))
    (hrel : ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → f z = F z) :
    Tendsto f (𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (F (x : ℂ))) := by
  apply (hF.continuousAt.tendsto.mono_left inf_le_left).congr'
  have him : ∀ᶠ z : ℂ in (𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [hrel.filter_mono inf_le_left, him] with z hz hi
  exact (hz hi).symm

theorem differentiableOn_offReal_extension {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | z.im ≠ 0}) {U : Set ℂ} (hU : IsOpen U)
    (hboundary : ∀ x : ℝ, (x : ℂ) ∈ U → ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧
      ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → f z = F z) :
    DifferentiableOn ℂ (extendFrom {z : ℂ | z.im ≠ 0} f) U := by
  apply differentiableOn_offReal_extension_of_limits hf hU
  intro x hx
  obtain ⟨F, hF, hrel⟩ := hboundary x hx
  exact ⟨F (x : ℂ), tendsto_offReal_of_analytic_germ hF hrel⟩

#print axioms differentiableOn_offReal_extension

end CatalanCore.Uniform.Decay.Machine.RH.Beta
