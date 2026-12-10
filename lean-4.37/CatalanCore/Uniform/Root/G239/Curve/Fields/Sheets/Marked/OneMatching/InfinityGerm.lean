module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Selection
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.InfinitySections

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Polynomial Bornology AlgebraicData CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem infinity_branch_matches_section {P : Parameters} {d : AlgebraicData P}
    (r : ℂ → ℂ) (hra : AnalyticOnNhd ℂ r {z : ℂ | 0 < z.im})
    (hrq : ∀ z, 0 < z.im → d.G (r z) z=0)
    (f : Fin 4 → ℂ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (hfr : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ i, (d.infinityPolynomial u).eval (f i u)=0)
    (hfi : ∀ᶠ u in 𝓝[≠] (0 : ℂ), Function.Injective (fun i => f i u)) :
    ∃ i, ∀ᶠ u in 𝓝 (0 : ℂ), u.im < 0 → u⁻¹*r u⁻¹=f i u := by
  let R : ℂ → ℂ := fun u => u⁻¹*r u⁻¹
  have hRa : AnalyticOnNhd ℂ R {u : ℂ | u.im < 0} := by
    intro u hu
    have hu0 : u ≠ 0 := by intro he; simpa [he] using hu
    have hi : AnalyticAt ℂ (fun v : ℂ => v⁻¹) u := analyticAt_id.inv hu0
    exact hi.mul ((hra u⁻¹ (inverse_im_pos hu)).comp (f := fun v : ℂ => v⁻¹) hi)
  have hlead : (d.infinityPolynomial 0).coeff 4 ≠ 0 := by rw [infinity_coefficient_four]; norm_num
  have hd : ∀ᶠ u in 𝓝 (0 : ℂ), (d.infinityPolynomial u).natDegree=4 := by
    have hn := (infinity_coefficient_continuous d 4).continuousAt.eventually (isOpen_ne.mem_nhds hlead)
    filter_upwards [hn] with u hu
    exact natDegree_eq_of_le_of_coeff_ne_zero (infinity_degree_le d u) hu
  have hfi' := eventually_nhdsWithin_iff.mp hfi
  apply analytic_lower_section_germ hRa hf
  filter_upwards [hfr,hd,hfi'] with u hu hd huinj
  intro huL
  have hu0 : u ≠ 0 := by intro he; simpa [he] using huL
  have hex := polynomial_four_roots_exhaust (d.infinityPolynomial u) (fun i => f i u)
    hd (huinj hu0) hu
  have hr : (d.infinityPolynomial u).eval (R u)=0 := by
    rw [infinity_rescaling d _ _ hu0]
    have he : R u*u=r u⁻¹ := by dsimp [R]; field_simp <;> ring
    rw [he,hrq u⁻¹ (inverse_im_pos huL),mul_zero]
  obtain ⟨i,hi⟩ := (hex (R u)).mp hr
  exact ⟨i,hi.symm⟩

theorem infinity_normalized_limit {r : ℂ → ℂ} {c : ℂ}
    (h : Tendsto (fun z : ℂ => z*r z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 c)) :
    Tendsto (fun u : ℂ => u⁻¹*r u⁻¹) (𝓝[{u : ℂ | u.im < 0}] (0 : ℂ)) (𝓝 c) := by
  have hi : Tendsto (fun u : ℂ => u⁻¹) (𝓝[{u : ℂ | u.im < 0}] (0 : ℂ))
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) := by
    apply tendsto_inf.mpr
    constructor
    · apply tendsto_inv₀_nhdsNE_zero.mono_left
      exact nhdsWithin_mono 0 (fun u hu => by
        change u ≠ 0
        intro he
        simpa [he] using hu)
    · apply tendsto_principal.mpr
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact inverse_im_pos hu
  exact h.comp hi

#print axioms infinity_branch_matches_section

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
