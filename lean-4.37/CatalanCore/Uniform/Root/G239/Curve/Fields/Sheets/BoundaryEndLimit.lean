module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryExtension
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.LocalCoefficients
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.PolynomialLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem physical_coefficients_continuous {P : Parameters} (d : AlgebraicData P) (i : ℕ) :
    Continuous (fun z : ℂ => (d.GPolynomial z).coeff i) := by
  have he : (fun z : ℂ => (d.GPolynomial z).coeff i) =
      fun z : ℂ => (quarticFamily (physicalCoefficients d) z).coeff i := by
    funext z
    rw [physicalFamily_eq]
  rw [he]
  simp only [quarticFamily,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X,Polynomial.coeff_C]
  split_ifs <;> fun_prop

theorem physical_coefficient_four {P : Parameters} (d : AlgebraicData P) (z : ℂ) :
    (d.GPolynomial z).coeff 4 = z^3*(z-1)^3*(z+1) := by
  norm_num only [AlgebraicData.GPolynomial,Polynomial.coeff_add,Polynomial.coeff_sub,
    Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C,
    ite_true,ite_false,add_zero,zero_add,sub_zero,zero_sub]

theorem upper_root_end_limit {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (a : ℝ) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham : a ≠ -1)
    (r : ℂ → ℂ) (hr : ContinuousOn r {z : ℂ | 0 < z.im})
    (hroot : ∀ z, 0 < z.im → d.G (r z) z = 0) :
    ∃ L : ℂ, d.G L a = 0 ∧ Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 L) := by
  have h0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have h1 : (a : ℂ) ≠ 1 := by exact_mod_cast ha1
  have hm : (a : ℂ) ≠ -1 := by exact_mod_cast ham
  have hlead : (d.GPolynomial (a : ℂ)).coeff 4 ≠ 0 := by
    rw [physical_coefficient_four]
    have hp : (a : ℂ)+1 ≠ 0 := by intro he; apply hm; linear_combination he
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.mpr h1))) hp
  have hdeg : ∀ᶠ z in 𝓝 (a : ℂ), (d.GPolynomial z).natDegree = 4 := by
    filter_upwards [eventually_ne_nhds h0,eventually_ne_nhds h1,eventually_ne_nhds hm] with z hz0 hz1 hzm
    exact h.degree z hz0 hz1 hzm
  have hcl : (a : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    simp only [Complex.ofReal_im,le_refl,mem_setOf_eq]
  apply Marked.polynomial_section_limit (convex_halfSpace_im_gt 0) hcl hr
    (fun i _ => (physical_coefficients_continuous d i).continuousAt) hlead hdeg
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hroot z hz

theorem simple_upper_limit_germ {P : Parameters} (d : AlgebraicData P) {r : ℂ → ℂ} {a : ℝ} {L : ℂ}
    (hlim : Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 L))
    (hG : d.G L a = 0) (hGy : d.Gy L a ≠ 0)
    (hroot : ∀ z, 0 < z.im → d.G (r z) z = 0) : HasUpperGerm r a := by
  obtain ⟨F,hF,hFa,_,hu⟩ := quartic_local_root d hG hGy
  refine ⟨F,hF,?_⟩
  apply (eventually_nhdsWithin_iff (s := {z : ℂ | 0 < z.im}) (p := fun z => r z = F z)).mp
  have huniq := ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim).eventually hu
  filter_upwards [huniq,self_mem_nhdsWithin] with z hz hzim
  exact (hz.mp (hroot z hzim)).symm

#print axioms upper_root_end_limit
#print axioms simple_upper_limit_germ

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

