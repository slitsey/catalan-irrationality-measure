module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.MassInversion
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BranchInfinity

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Bornology Set

theorem tendsto_rowCauchy_zero {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    Tendsto (rowCauchy p t k e)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  let F : Filter ℂ := cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}
  have him : ∀ᶠ z : ℂ in F, z.im ≠ 0 := by
    simp only [F, eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  have hpr₁ : Tendsto z₁ F (𝓟 {z : ℂ | z.im ≠ 0}) :=
    tendsto_principal.mpr (him.mono (fun z hz => z₁_im_ne_zero hz))
  have hpr₂ : Tendsto z₂ F (𝓟 {z : ℂ | z.im ≠ 0}) :=
    tendsto_principal.mpr (him.mono (fun z hz => z₂_im_ne_zero hz))
  have hnear := (tendsto_mul_cauchy_rowMass_zero hp t k e he he').comp
    (tendsto_inf.mpr ⟨tendsto_z₁_zero, hpr₁⟩)
  have hfar := (tendsto_cauchy_rowMass_zero hp t k e he he').comp
    (tendsto_inf.mpr ⟨tendsto_z₂_cobounded, hpr₂⟩)
  have ht := (tendsto_z₂_div_sq.mul hfar).sub (tendsto_inv_sq_zero.mul hnear)
  have ht' : Tendsto (fun z : ℂ => z₂ z / sq z * cauchy (rowMass p t k e) (z₂ z) -
      (sq z)⁻¹ * (z₁ z * cauchy (rowMass p t k e) (z₁ z))) F (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, sub_zero] using ht
  apply ht'.congr'
  filter_upwards [him] with z hz
  rw [rowCauchy_branches hp t k e he he' hz]
  ring

#print axioms tendsto_rowCauchy_zero

end CatalanCore.Uniform.Decay.Machine.RH.Beta
