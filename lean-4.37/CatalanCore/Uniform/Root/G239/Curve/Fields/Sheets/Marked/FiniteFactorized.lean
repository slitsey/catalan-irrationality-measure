module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SectionLimits
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric

theorem finite_residues_factorized {P : Parameters} {d : AlgebraicData P}
    {e : CatalanCore.Uniform.Decay.Machine.RH.Ends} (h : QuarticRegular d e)
    (b : Bool) (r : Fin 4 → ℂ → ℂ) (hc : ∀ i, ContinuousOn (r i) {z | 0 < z.im})
    (hr : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hi : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) :
    ∃ c : Fin 4 → ℂ,
      (∀ i, (finitePolePolynomial d b (finitePole b)).IsRoot (c i) ∧
        Tendsto (fun z : ℂ => (z-finitePole b)*r i z)
          (𝓝[{z : ℂ | 0 < z.im}] (finitePole b)) (𝓝 (c i))) ∧
      finitePolePolynomial d b (finitePole b)=
        C (if b then 2 else -1)*∏ i : Fin 4, (X-C (c i)) := by
  let R : Fin 4 → ℂ → ℂ := fun i z => (z-finitePole b)*r i z
  have hRc (i : Fin 4) : ContinuousOn (R i) {z : ℂ | 0 < z.im} :=
    (continuousOn_id.sub continuousOn_const).mul (hc i)
  have hlead : (finitePolePolynomial d b (finitePole b)).coeff 4 ≠ 0 := by
    rw [finite_pole_coefficient_four]; cases b <;> norm_num [finitePole]
  have hdeg : ∀ᶠ z in 𝓝 (finitePole b), (finitePolePolynomial d b z).natDegree=4 := by
    have hne := (finite_pole_coefficient_continuous d b 4).continuousAt.eventually (isOpen_ne.mem_nhds hlead)
    filter_upwards [hne] with z hz
    exact natDegree_eq_of_le_of_coeff_ne_zero (finite_pole_degree_le d b z) hz
  have ha : finitePole b ∈ closure {z : ℂ | 0 < z.im} := by
    cases b
    · simpa only [finitePole,Bool.false_eq_true,ite_false,Complex.ofReal_zero] using real_mem_closure_upper 0
    · simpa only [finitePole,ite_true,Complex.ofReal_one] using real_mem_closure_upper 1
  have hroot (i : Fin 4) : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (finitePole b),
      (finitePolePolynomial d b z).IsRoot (R i z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    change (finitePolePolynomial d b z).eval ((z-finitePole b)*r i z)=0
    rw [finite_pole_rescaling,hr i z hz,mul_zero]
  have hpim : (finitePole b).im=0 := by cases b <;> simp [finitePole]
  have hwp : finitePole b ≠ d.w := by intro he; have hh := h.w_im; rw [← he,hpim] at hh; exact lt_irrefl _ hh
  have hri : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (finitePole b), Function.Injective (fun i => R i z) := by
    filter_upwards [self_mem_nhdsWithin,(eventually_ne_nhds hwp).filter_mono nhdsWithin_le_nhds] with z hz hzw
    have hn : z-finitePole b ≠ 0 := by intro he; have he' := sub_eq_zero.mp he; have hh := hz; rw [he',hpim] at hh; exact lt_irrefl _ hh
    intro i j he
    exact hi z hz hzw (mul_left_cancel₀ hn he)
  obtain ⟨c,hc0,hf⟩ := quartic_sections_limit_factorization (convex_halfSpace_im_gt 0) ha R hRc
    (fun i hi => (finite_pole_coefficient_continuous d b i).continuousAt) hlead hdeg hroot hri
  refine ⟨c,hc0,?_⟩
  have he : (finitePolePolynomial d b (finitePole b)).coeff 4=(if b then 2 else -1) := by
    rw [finite_pole_coefficient_four]; cases b <;> norm_num [finitePole]
  simpa only [he] using hf

#print axioms finite_residues_factorized
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
