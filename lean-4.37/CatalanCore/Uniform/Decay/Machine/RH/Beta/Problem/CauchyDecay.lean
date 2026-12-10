module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyInversion

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Bornology Set

theorem tendsto_cauchy_zero_of_inverted_endpoint {F : ℝ → ℂ} (hF : Integrable F)
    (hzero : Tendsto (fun z : ℂ => z * cauchy (invertedMass F) z)
      (𝓝 0 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0)) :
    Tendsto (cauchy F) (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  let G : Filter ℂ := cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}
  have him : ∀ᶠ z : ℂ in G, z.im ≠ 0 := by
    simp only [G, eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  have hinv : Tendsto (fun z : ℂ => z⁻¹) G (𝓝 0) := tendsto_inv₀_cobounded.mono_left inf_le_left
  have hpr : Tendsto (fun z : ℂ => z⁻¹) G (𝓟 {z : ℂ | z.im ≠ 0}) :=
    tendsto_principal.mpr (him.mono (fun z hz => inv_im_ne_zero hz))
  have he := hzero.comp (tendsto_inf.mpr ⟨hinv, hpr⟩)
  have hc : Tendsto (fun _ : ℂ => ∫ x : ℝ, invertedMass F x) G
      (𝓝 (∫ x : ℝ, invertedMass F x)) := tendsto_const_nhds
  have ht := hinv.neg.mul (hc.add he)
  have ht' : Tendsto (fun z : ℂ => -z⁻¹ *
      ((∫ x : ℝ, invertedMass F x) + z⁻¹ * cauchy (invertedMass F) z⁻¹)) G (𝓝 0) := by
    simpa only [Function.comp_apply, neg_zero, zero_mul] using ht
  apply ht'.congr'
  filter_upwards [him] with z hz
  exact (cauchy_inversion hF hz).symm

#print axioms tendsto_cauchy_zero_of_inverted_endpoint

end CatalanCore.Uniform.Decay.Machine.RH.Beta
