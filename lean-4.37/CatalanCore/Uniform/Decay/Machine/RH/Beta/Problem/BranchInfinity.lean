module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootInfinity
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyBranches

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Bornology Set

theorem tendsto_z₁_zero : Tendsto z₁
    (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have ht := (tendsto_z₁_mul.mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)).mul
    (tendsto_inv₀_cobounded.mono_left inf_le_left)
  simp only [mul_zero] at ht
  apply ht.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  have hz0 : z ≠ 0 := by intro he; apply hz; simp [he]
  rw [mul_assoc, mul_inv_cancel₀ hz0, mul_one]

theorem tendsto_z₂_cobounded : Tendsto z₂
    (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (cobounded ℂ) := by
  have hp : Tendsto z₁ (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓟 {(0 : ℂ)}ᶜ) :=
    tendsto_principal.mpr (Eventually.of_forall (fun z => z₁_ne_zero z))
  have ht := tendsto_inv₀_nhdsNE_zero.comp (tendsto_inf.mpr ⟨tendsto_z₁_zero, hp⟩)
  have heq : (fun z : ℂ => (z₁ z)⁻¹) = z₂ := by
    funext z
    exact inv_eq_of_mul_eq_one_right (z₁_mul_z₂ z)
  change Tendsto (fun z : ℂ => (z₁ z)⁻¹) _ _ at ht
  rwa [heq] at ht

theorem tendsto_inv_sq_zero : Tendsto (fun z : ℂ => (sq z)⁻¹)
    (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hq := tendsto_sq_ratio.mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)
  have ht := (hq.inv₀ (by norm_num)).mul (tendsto_inv₀_cobounded.mono_left inf_le_left)
  simp only [inv_one, mul_zero] at ht
  apply ht.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  have hz0 : z ≠ 0 := by intro he; apply hz; simp [he]
  field_simp [hz0, sq_ne_zero_offReal hz]

theorem tendsto_z₂_div_sq : Tendsto (fun z : ℂ => z₂ z / sq z)
    (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 2) := by
  have hq := tendsto_sq_ratio.mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)
  have ht := (tendsto_z₂_ratio.mono_left inf_le_left).div hq (by norm_num)
  simp only [div_one] at ht
  apply ht.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  have hz0 : z ≠ 0 := by intro he; apply hz; simp [he]
  dsimp only [Pi.div_apply]
  field_simp [hz0, sq_ne_zero_offReal hz]

#print axioms tendsto_z₂_cobounded
#print axioms tendsto_inv_sq_zero

end CatalanCore.Uniform.Decay.Machine.RH.Beta
