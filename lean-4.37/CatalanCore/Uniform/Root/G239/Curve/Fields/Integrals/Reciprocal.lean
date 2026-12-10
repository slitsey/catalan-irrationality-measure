module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.ExteriorReflection
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Field.Lemmas

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex Bornology

 theorem exterior_residue_removable {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hf : ∀ z : ℂ, R < ‖z‖ → DifferentiableAt ℂ f z)
    (ht : Tendsto (fun z : ℂ => z*f z) (cobounded ℂ) (𝓝 a)) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧
      ∀ᶠ u : ℂ in 𝓝[≠] (0 : ℂ), Q u=-(u⁻¹)^2*(f u⁻¹-a*u) := by
  let q : ℂ → ℂ := fun u => -(u⁻¹)^2*(f u⁻¹-a*u)
  let H : ℂ → ℂ := fun u => u*q u
  have hH0 : H 0=0 := by simp [H]
  have hlim : Tendsto H (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have ht' := (tendsto_const_nhds (x := a)).sub (ht.comp (tendsto_inv₀_nhdsNE_zero :
      Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] (0 : ℂ)) (cobounded ℂ)))
    have ht'' : Tendsto (fun u : ℂ => a-u⁻¹*f u⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def,sub_self] using ht'
    apply ht''.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    dsimp [H,q]
    field_simp
    <;> ring
  have hHc : ContinuousAt H 0 := by
    rw [← continuousWithinAt_compl_self]
    change Tendsto H (𝓝[≠] (0 : ℂ)) (𝓝 (H 0))
    rw [hH0]
    exact hlim
  have hout : ∀ᶠ u : ℂ in 𝓝[≠] (0 : ℂ), R < ‖u⁻¹‖ :=
    (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).eventually (eventually_gt_atTop R)
  have hd : ∀ᶠ u : ℂ in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ H u := by
    filter_upwards [hout,self_mem_nhdsWithin] with u hu hun
    have hun' : u ≠ 0 := hun
    have hi : DifferentiableAt ℂ (fun u : ℂ => u⁻¹) u := differentiableAt_id.inv hun'
    have hq : DifferentiableAt ℂ q u := by
      dsimp [q]
      exact (hi.pow 2).neg.mul (((hf _ hu).comp u hi).sub (differentiableAt_id.const_mul a))
    exact differentiableAt_id.mul hq
  have hHa : AnalyticAt ℂ H 0 := analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hHc
  refine ⟨dslope H 0,hHa.dslope 0,?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u ≠ 0 := hu
  rw [dslope_of_ne H hu']
  simp only [slope,hH0,sub_zero,smul_eq_mul]
  dsimp [H,q]
  field_simp
  <;> ring

#print axioms exterior_residue_removable
end CatalanCore.Uniform.Root.G239.Curve
