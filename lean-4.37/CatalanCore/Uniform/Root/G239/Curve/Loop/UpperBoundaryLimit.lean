module
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
public import CatalanCore.Uniform.Root.G239.Curve.QuarticDegree
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.PolynomialLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.LoopLabels
open Filter Topology Set Polynomial CatalanMeasure.Parametric

theorem GPolynomial_coeff_continuous {P : Parameters} (d : AlgebraicData P) (i : ℕ) :
    Continuous (fun z : ℂ => (d.GPolynomial z).coeff i) := by
  simp only [AlgebraicData.GPolynomial,Polynomial.coeff_add,Polynomial.coeff_sub,
    Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C]
  unfold AlgebraicData.N2 AlgebraicData.N3 AlgebraicData.N4
  split_ifs <;> fun_prop

theorem upper_root_limit_at_half {P : Parameters} (d : AlgebraicData P)
    (r : ℂ → ℂ) (hr : ContinuousOn r {z : ℂ | 0<z.im})
    (hroot : ∀ z,0<z.im → d.G (r z) z=0) :
    ∃ L : ℂ, Tendsto r (𝓝[{z : ℂ | 0<z.im}] (1/2:ℂ)) (𝓝 L) := by
  have hclosure : (1/2:ℂ)∈closure {z : ℂ | 0<z.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    norm_num
  have hlead : (d.GPolynomial (1/2)).coeff 4≠0 := by
    simp only [AlgebraicData.GPolynomial,Polynomial.coeff_add,Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C]
    norm_num
  have hdeg : ∀ᶠ z : ℂ in 𝓝 (1/2:ℂ), (d.GPolynomial z).natDegree=4 := by
    filter_upwards [eventually_ne_nhds (by norm_num : (1/2:ℂ)≠0),
      eventually_ne_nhds (by norm_num : (1/2:ℂ)≠1),
      eventually_ne_nhds (by norm_num : (1/2:ℂ)≠-1)] with z h0 h1 hm
    exact d.GPolynomial_degree z h0 h1 hm
  have hroots : ∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (1/2:ℂ), (d.GPolynomial z).IsRoot (r z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hroot z hz
  obtain ⟨L,hL,ht⟩ := Fields.Sheets.Marked.polynomial_section_limit
    (F:=d.GPolynomial) (n:=4) (convex_halfSpace_im_gt 0) hclosure hr
    (fun i hi => (GPolynomial_coeff_continuous d i).continuousAt) hlead hdeg hroots
  exact ⟨L,ht⟩

#print axioms upper_root_limit_at_half
end CatalanCore.Uniform.Root.G239.Curve.LoopLabels
