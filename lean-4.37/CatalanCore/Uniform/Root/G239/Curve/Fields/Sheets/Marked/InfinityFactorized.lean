module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SectionLimits
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial Bornology CatalanMeasure.Parametric

theorem infinity_residues_factorized {P : Parameters} {d : AlgebraicData P}
    {e : CatalanCore.Uniform.Decay.Machine.RH.Ends} (h : QuarticRegular d e)
    (r : Fin 4 → ℂ → ℂ) (hc : ∀ i, ContinuousOn (r i) {z | 0 < z.im})
    (hr : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hi : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) :
    ∃ c : Fin 4 → ℂ,
      (∀ i, (d.infinityPolynomial 0).IsRoot (c i) ∧
        Tendsto (fun z : ℂ => z*r i z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (c i))) ∧
      d.infinityPolynomial 0=∏ i : Fin 4, (X-C (c i)) := by
  let R : Fin 4 → ℂ → ℂ := fun i u => u⁻¹*r i u⁻¹
  have hRc (i : Fin 4) : ContinuousOn (R i) {u : ℂ | u.im < 0} := by
    intro u hu
    have hn : u ≠ 0 := by intro he; simpa [he] using hu
    have hInv := continuousAt_inv₀ hn
    have hru := (hc i).continuousAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (inverse_im_pos hu))
    exact (hInv.mul (hru.comp hInv)).continuousWithinAt
  have hlead : (d.infinityPolynomial 0).coeff 4 ≠ 0 := by rw [infinity_coefficient_four]; norm_num
  have hdeg : ∀ᶠ u in 𝓝 (0 : ℂ), (d.infinityPolynomial u).natDegree=4 := by
    have hne := (infinity_coefficient_continuous d 4).continuousAt.eventually (isOpen_ne.mem_nhds hlead)
    filter_upwards [hne] with u hu
    exact natDegree_eq_of_le_of_coeff_ne_zero (infinity_degree_le d u) hu
  have hroot (i : Fin 4) : ∀ᶠ u in 𝓝[{u : ℂ | u.im < 0}] (0 : ℂ), (d.infinityPolynomial u).IsRoot (R i u) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hn : u ≠ 0 := by intro he; simpa [he] using hu
    change (d.infinityPolynomial u).eval (u⁻¹*r i u⁻¹)=0
    rw [infinity_rescaling d _ _ hn]
    have he : u⁻¹*r i u⁻¹*u=r i u⁻¹ := by field_simp <;> ring
    rw [he,hr i u⁻¹ (inverse_im_pos hu),mul_zero]
  have hwi : d.w⁻¹ ≠ 0 := inv_ne_zero (upper_ne_real h.w_im 0)
  have hri : ∀ᶠ u in 𝓝[{u : ℂ | u.im < 0}] (0 : ℂ), Function.Injective (fun i => R i u) := by
    filter_upwards [self_mem_nhdsWithin,(eventually_ne_nhds hwi.symm).filter_mono nhdsWithin_le_nhds] with u hu huw
    have hn : u ≠ 0 := by intro he; simpa [he] using hu
    have hiw : u⁻¹ ≠ d.w := by intro he; apply huw; simpa only [inv_inv] using congrArg Inv.inv he
    intro i j he
    apply hi u⁻¹ (inverse_im_pos hu) hiw
    exact mul_left_cancel₀ (inv_ne_zero hn) he
  have ha : (0 : ℂ) ∈ closure {u : ℂ | u.im < 0} := by rw [Complex.closure_setOfPred_im_lt]; simp
  obtain ⟨c,hc0,hf⟩ := quartic_sections_limit_factorization (convex_halfSpace_im_lt 0) ha R hRc
    (fun i hi => (infinity_coefficient_continuous d i).continuousAt) hlead hdeg hroot hri
  have hInv : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝[{u : ℂ | u.im < 0}] (0 : ℂ)) := by
    apply tendsto_inf.mpr
    constructor
    · exact Filter.tendsto_inv₀_cobounded.mono_left inf_le_left
    · apply tendsto_principal.mpr
      apply eventually_inf_principal.mpr
      exact Eventually.of_forall (fun z hz => inverse_im_neg hz)
  refine ⟨c,fun i => ⟨(hc0 i).1,?_⟩,?_⟩
  · simpa only [R,Function.comp_def,inv_inv] using (hc0 i).2.comp hInv
  · simpa only [infinity_coefficient_four,sub_zero,one_pow,add_zero,Polynomial.C_1,one_mul] using hf

#print axioms infinity_residues_factorized
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
