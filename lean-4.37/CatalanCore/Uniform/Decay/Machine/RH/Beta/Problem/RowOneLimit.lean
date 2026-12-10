module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.QuotientLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootOne

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Set

theorem rowCauchy_quadratic_branches {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {z : ℂ} (hz : z.im ≠ 0) :
    rowCauchy p t k e z =
      2 * (∫ s : ℝ, ((s : ℂ) - 1) * quotientMass p t k e s) +
      (4 * z - 2) * (∫ s : ℝ, quotientMass p t k e s) +
      z₂ z * ((z₂ z - 1) / sq z) * ((z₂ z - 1) * cauchy (quotientMass p t k e) (z₂ z)) -
      z₁ z * ((z₁ z - 1) / sq z) * ((z₁ z - 1) * cauchy (quotientMass p t k e) (z₁ z)) := by
  rw [rowCauchy_branches hp t k e he he' hz,
    cauchy_rowMass_quadratic hp t k e he he' (z₂_im_ne_zero hz),
    cauchy_rowMass_quadratic hp t k e he he' (z₁_im_ne_zero hz)]
  field_simp [sq_ne_zero_offReal hz]
  simp only [z₁, z₂]
  ring

theorem tendsto_rowCauchy_one {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    Tendsto (rowCauchy p t k e) (𝓝 1 ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
      (𝓝 (2 * (∫ s : ℝ, ((s : ℂ) - 1) * quotientMass p t k e s) +
        2 * (∫ s : ℝ, quotientMass p t k e s))) := by
  let F : Filter ℂ := 𝓝 1 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}
  have him : ∀ᶠ z : ℂ in F, z.im ≠ 0 := by
    simp only [F, eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  have ht₁ : Tendsto z₁ F (𝓝 1) := (tendsto_z₁_endpoint (by norm_num : (1 : ℂ) ^ 2 = 1)).mono_left inf_le_left
  have ht₂ : Tendsto z₂ F (𝓝 1) := (tendsto_z₂_endpoint (by norm_num : (1 : ℂ) ^ 2 = 1)).mono_left inf_le_left
  have hpr₁ : Tendsto z₁ F (𝓟 {z : ℂ | z.im ≠ 0}) :=
    tendsto_principal.mpr (him.mono (fun z hz => z₁_im_ne_zero hz))
  have hpr₂ : Tendsto z₂ F (𝓟 {z : ℂ | z.im ≠ 0}) :=
    tendsto_principal.mpr (him.mono (fun z hz => z₂_im_ne_zero hz))
  have hQ := tendsto_mul_cauchy_quotientMass hp t k e he he'
  have hQ₁ := hQ.comp (tendsto_inf.mpr ⟨ht₁, hpr₁⟩)
  have hQ₂ := hQ.comp (tendsto_inf.mpr ⟨ht₂, hpr₂⟩)
  have hrem₁ : Tendsto (fun z : ℂ => z₁ z * ((z₁ z - 1) / sq z) *
      ((z₁ z - 1) * cauchy (quotientMass p t k e) (z₁ z))) F (𝓝 0) := by
    simpa only [Function.comp_apply, one_mul, mul_zero] using
      (ht₁.mul tendsto_z₁_sub_one_div_sq).mul hQ₁
  have hrem₂ : Tendsto (fun z : ℂ => z₂ z * ((z₂ z - 1) / sq z) *
      ((z₂ z - 1) * cauchy (quotientMass p t k e) (z₂ z))) F (𝓝 0) := by
    simpa only [Function.comp_apply, one_mul, mul_zero] using
      (ht₂.mul tendsto_z₂_sub_one_div_sq).mul hQ₂
  let A : ℂ := ∫ s : ℝ, quotientMass p t k e s
  let B : ℂ := ∫ s : ℝ, ((s : ℂ) - 1) * quotientMass p t k e s
  have hmain : Tendsto (fun z : ℂ => 2 * B + (4 * z - 2) * A) F (𝓝 (2 * B + 2 * A)) := by
    have hc : Continuous (fun z : ℂ => 2 * B + (4 * z - 2) * A) := by fun_prop
    convert (hc.tendsto (1 : ℂ)).mono_left (inf_le_left : F ≤ 𝓝 (1 : ℂ)) using 1 <;> norm_num
  have ht := (hmain.add hrem₂).sub hrem₁
  simp only [add_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [him] with z hz
  exact (rowCauchy_quadratic_branches hp t k e he he' hz).symm

#print axioms tendsto_rowCauchy_one

end CatalanCore.Uniform.Decay.Machine.RH.Beta
