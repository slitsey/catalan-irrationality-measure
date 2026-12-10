module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.PolynomialLimit
public import CatalanCore.Uniform.Root.G239.Curve.LocalPolynomials
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Metric Complex Polynomial Bornology CatalanMeasure.Parametric

theorem infinity_rescaling {P : Parameters} (d : AlgebraicData P) (r u : ℂ) (hu : u ≠ 0) :
    (d.infinityPolynomial u).eval r = u^3*d.G (r*u) u⁻¹ := by
  simp only [AlgebraicData.infinityPolynomial,AlgebraicData.G,AlgebraicData.GPolynomial,
    AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
  field_simp
  <;> ring

theorem infinity_coefficient_continuous {P : Parameters} (d : AlgebraicData P) (i : ℕ) :
    Continuous (fun u : ℂ => (d.infinityPolynomial u).coeff i) := by
  simp only [AlgebraicData.infinityPolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
  split_ifs <;> fun_prop

theorem infinity_coefficient_four {P : Parameters} (d : AlgebraicData P) (u : ℂ) :
    (d.infinityPolynomial u).coeff 4 = (1-u)^3*(1+u) := by
  simp only [AlgebraicData.infinityPolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

theorem infinity_degree_le {P : Parameters} (d : AlgebraicData P) (u : ℂ) :
    (d.infinityPolynomial u).natDegree ≤ 4 := by
  unfold AlgebraicData.infinityPolynomial
  compute_degree

theorem inverse_im_pos {u : ℂ} (hu : u.im < 0) : 0 < u⁻¹.im := by
  have hn : u ≠ 0 := by intro he; simpa [he] using hu
  rw [Complex.inv_im]
  exact div_pos (neg_pos.mpr hu) (Complex.normSq_pos.mpr hn)

theorem inverse_im_neg {u : ℂ} (hu : 0 < u.im) : u⁻¹.im < 0 := by
  have hn : u ≠ 0 := by intro he; simpa [he] using hu
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hu) (Complex.normSq_pos.mpr hn)

theorem infinity_residue_limit {P : Parameters} (d : AlgebraicData P) (r : ℂ → ℂ)
    (hc : ContinuousOn r {z : ℂ | 0 < z.im}) (hr : ∀ z, 0 < z.im → d.G (r z) z = 0) :
    ∃ c : ℂ, (d.infinityPolynomial 0).IsRoot c ∧
      Tendsto (fun z : ℂ => z*r z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 c) := by
  let R : ℂ → ℂ := fun u => u⁻¹*r u⁻¹
  have hRc : ContinuousOn R {u : ℂ | u.im < 0} := by
    intro u hu
    have hn : u ≠ 0 := by intro he; simpa [he] using hu
    have hi := continuousAt_inv₀ hn
    have hru := hc.continuousAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (inverse_im_pos hu))
    exact (hi.mul (hru.comp hi)).continuousWithinAt
  have hlead : (d.infinityPolynomial 0).coeff 4 ≠ 0 := by rw [infinity_coefficient_four]; norm_num
  have hne : ∀ᶠ u in 𝓝 (0 : ℂ), (d.infinityPolynomial u).coeff 4 ≠ 0 :=
    (infinity_coefficient_continuous d 4).continuousAt.eventually (isOpen_ne.mem_nhds hlead)
  have hd : ∀ᶠ u in 𝓝 (0 : ℂ), (d.infinityPolynomial u).natDegree = 4 := by
    filter_upwards [hne] with u hu
    exact natDegree_eq_of_le_of_coeff_ne_zero (infinity_degree_le d u) hu
  have ha : (0 : ℂ) ∈ closure {u : ℂ | u.im < 0} := by
    rw [Complex.closure_setOfPred_im_lt]
    simp
  obtain ⟨c,hc0,ht⟩ := polynomial_section_limit (convex_halfSpace_im_lt 0) ha hRc
    (fun i hi => (infinity_coefficient_continuous d i).continuousAt) hlead hd (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hn : u ≠ 0 := by intro he; simpa [he] using hu
      change (d.infinityPolynomial u).eval (u⁻¹*r u⁻¹) = 0
      rw [infinity_rescaling d _ _ hn]
      have he : u⁻¹*r u⁻¹*u = r u⁻¹ := by field_simp <;> ring
      rw [he,hr u⁻¹ (inverse_im_pos hu),mul_zero])
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝[{u : ℂ | u.im < 0}] (0 : ℂ)) := by
    apply tendsto_inf.mpr
    constructor
    · exact Filter.tendsto_inv₀_cobounded.mono_left inf_le_left
    · apply tendsto_principal.mpr
      apply eventually_inf_principal.mpr
      exact Eventually.of_forall (fun z hz => inverse_im_neg hz)
  refine ⟨c,hc0,?_⟩
  simpa only [R,Function.comp_def,inv_inv] using ht.comp hi
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

