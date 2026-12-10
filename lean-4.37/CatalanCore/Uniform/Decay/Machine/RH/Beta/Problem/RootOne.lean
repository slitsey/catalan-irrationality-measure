module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyBranches
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootEndpoints

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set

theorem tendsto_sub_one_div_sq :
    Tendsto (fun z : ℂ => (z - 1) / sq z)
      (𝓝 1 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc : Continuous (fun z : ℂ => ‖z + 1‖) := by fun_prop
  have hs : ∀ᶠ z : ℂ in 𝓝 1, 1 < ‖z + 1‖ := by
    apply hc.continuousAt.eventually
    apply isOpen_Ioi.eventually_mem
    norm_num
  have ht : Tendsto (fun z : ℂ => Real.sqrt ‖z - 1‖) (𝓝 1) (𝓝 0) := by
    have hh : Continuous (fun z : ℂ => Real.sqrt ‖z - 1‖) := by fun_prop
    simpa using hh.tendsto (1 : ℂ)
  apply squeeze_zero' (Eventually.of_forall (fun z => norm_nonneg _)) _ (ht.mono_left inf_le_left)
  have him : ∀ᶠ z : ℂ in (𝓝 1 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [hs.filter_mono inf_le_left, him] with z hs hz
  have hn₁ : ‖z - 1‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro heq
    apply hz
    have hh := congrArg Complex.im heq
    simpa using hh
  have hn₂ : ‖z + 1‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs)
  have heq : ‖(z - 1) / sq z‖ ^ 2 = ‖z - 1‖ / ‖z + 1‖ := by
    rw [norm_div, div_pow, norm_sq_product]
    field_simp [hn₁, hn₂]
    <;> ring
  have hb : ‖z - 1‖ / ‖z + 1‖ ≤ ‖z - 1‖ :=
    div_le_self (norm_nonneg _) hs.le
  have hroot := Real.sq_sqrt (norm_nonneg (z - 1))
  nlinarith [norm_nonneg ((z - 1) / sq z), Real.sqrt_nonneg ‖z - 1‖]

theorem tendsto_z₂_sub_one_div_sq :
    Tendsto (fun z : ℂ => (z₂ z - 1) / sq z)
      (𝓝 1 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 1) := by
  have him : ∀ᶠ z : ℂ in (𝓝 1 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  have ht := tendsto_sub_one_div_sq.add_const (1 : ℂ)
  simp only [zero_add] at ht
  apply ht.congr'
  filter_upwards [him] with z hz
  unfold z₂
  field_simp [sq_ne_zero_offReal hz]
  <;> ring

theorem tendsto_z₁_sub_one_div_sq :
    Tendsto (fun z : ℂ => (z₁ z - 1) / sq z)
      (𝓝 1 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (-1)) := by
  have him : ∀ᶠ z : ℂ in (𝓝 1 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  have ht := tendsto_sub_one_div_sq.sub_const (1 : ℂ)
  simp only [zero_sub] at ht
  apply ht.congr'
  filter_upwards [him] with z hz
  unfold z₁
  field_simp [sq_ne_zero_offReal hz]
  <;> ring

#print axioms tendsto_sub_one_div_sq

end CatalanCore.Uniform.Decay.Machine.RH.Beta
