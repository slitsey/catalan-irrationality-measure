module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootOne

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set

theorem norm_sq_neg (z : ℂ) : ‖sq (-z)‖ = ‖sq z‖ := by
  rw [norm_sq_eq_sqrt, norm_sq_eq_sqrt, neg_sq]

theorem tendsto_add_one_div_sq :
    Tendsto (fun z : ℂ => (z + 1) / sq z)
      (𝓝 (-1) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hneg : Tendsto (fun z : ℂ => -z)
      (𝓝 (-1) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 1) := by
    simpa only [neg_neg] using (continuous_neg.tendsto (-1 : ℂ)).mono_left
      (inf_le_left : 𝓝 (-1 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ 𝓝 (-1 : ℂ))
  have hpr : Tendsto (fun z : ℂ => -z)
      (𝓝 (-1) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓟 {z : ℂ | z.im ≠ 0}) := by
    apply tendsto_principal.mpr
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => by simpa using hz)
  have ht := (tendsto_sub_one_div_sq.comp (tendsto_inf.mpr ⟨hneg, hpr⟩)).norm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z => by
    simp only [Function.comp_apply, norm_div, norm_sq_neg,
      show -z - 1 = -(z + 1) by ring, norm_neg])

theorem tendsto_zero_div_sq :
    Tendsto (fun z : ℂ => z / sq z)
      (𝓝 0 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hc : Continuous (fun z : ℂ => ‖sq z‖) := by
    have hh : Continuous (fun z : ℂ => Real.sqrt ‖z ^ 2 - 1‖) := by fun_prop
    simpa only [norm_sq_eq_sqrt] using hh
  have hs : ∀ᶠ z : ℂ in 𝓝 0, (1 / 2 : ℝ) < ‖sq z‖ := by
    apply hc.continuousAt.eventually
    apply isOpen_Ioi.eventually_mem
    norm_num [norm_sq_eq_sqrt]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun z : ℂ => 2 * ‖z‖) (𝓝 0 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
    have hh : Continuous (fun z : ℂ => 2 * ‖z‖) := by fun_prop
    simpa using (hh.tendsto (0 : ℂ)).mono_left inf_le_left
  apply squeeze_zero' (Eventually.of_forall (fun z => norm_nonneg _)) _ ht
  filter_upwards [hs.filter_mono inf_le_left] with z hz
  rw [norm_div]
  apply (div_le_iff₀ (lt_trans (by norm_num) hz)).mpr
  nlinarith [norm_nonneg z]

theorem tendsto_endpoint_div_sq {c : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    Tendsto (fun z : ℂ => (z - (c : ℂ)) / sq z)
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  rcases hc with rfl | rfl | rfl
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add] using tendsto_add_one_div_sq
  · simpa only [Complex.ofReal_zero, sub_zero] using tendsto_zero_div_sq
  · simpa only [Complex.ofReal_one] using tendsto_sub_one_div_sq

#print axioms tendsto_endpoint_div_sq

end CatalanCore.Uniform.Decay.Machine.RH.Beta
