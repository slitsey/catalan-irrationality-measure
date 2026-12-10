module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.PolynomialLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.QuarticBounds
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Metric Complex Polynomial CatalanMeasure.Parametric
noncomputable def finitePole (b : Bool) : ℂ := if b then 1 else 0
noncomputable def finitePolePolynomial {P : Parameters} (d : AlgebraicData P) (b : Bool) : ℂ → ℂ[X] :=
  if b then d.onePolynomial else d.zeroPolynomial

theorem finite_pole_coefficient_continuous {P : Parameters} (d : AlgebraicData P) (b : Bool) (i : ℕ) :
    Continuous (fun z => (finitePolePolynomial d b z).coeff i) := by
  cases b <;> simp only [finitePolePolynomial,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    simp only [AlgebraicData.zeroPolynomial,AlgebraicData.onePolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    unfold AlgebraicData.N2 AlgebraicData.N3 AlgebraicData.N4
    split_ifs <;> fun_prop

theorem finite_pole_coefficient_four {P : Parameters} (d : AlgebraicData P) (b : Bool) (z : ℂ) :
    (finitePolePolynomial d b z).coeff 4 = if b then z^3*(z+1) else (z-1)^3*(z+1) := by
  cases b <;> simp only [finitePolePolynomial,Bool.false_eq_true,ite_false,ite_true,
    AlgebraicData.zeroPolynomial,AlgebraicData.onePolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] <;> norm_num

theorem finite_pole_degree_le {P : Parameters} (d : AlgebraicData P) (b : Bool) (z : ℂ) :
    (finitePolePolynomial d b z).natDegree ≤ 4 := by
  cases b <;> simp only [finitePolePolynomial,Bool.false_eq_true,ite_false,ite_true]
  all_goals first | (unfold AlgebraicData.zeroPolynomial; compute_degree) | (unfold AlgebraicData.onePolynomial; compute_degree)

theorem finite_pole_rescaling {P : Parameters} (d : AlgebraicData P) (b : Bool) (w z : ℂ) :
    (finitePolePolynomial d b z).eval ((z-finitePole b)*w) = (z-finitePole b)*d.G w z := by
  cases b
  · simpa only [finitePolePolynomial,finitePole,Bool.false_eq_true,ite_false,sub_zero] using EndsProof.zero_rescaling d w z
  · simpa only [finitePolePolynomial,finitePole,ite_true] using EndsProof.one_rescaling d w z

theorem real_mem_closure_upper (a : ℝ) : (a : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
  simpa only [Complex.closure_setOfPred_lt_im,Set.mem_setOf_eq,Complex.ofReal_im] using (show (0 : ℝ) ≤ 0 from le_rfl)

theorem finite_pole_residue_limit {P : Parameters} (d : AlgebraicData P) (b : Bool) (r : ℂ → ℂ)
    (hc : ContinuousOn r {z : ℂ | 0 < z.im}) (hr : ∀ z, 0 < z.im → d.G (r z) z = 0) :
    ∃ c : ℂ, (finitePolePolynomial d b (finitePole b)).IsRoot c ∧
      Tendsto (fun z : ℂ => (z-finitePole b)*r z) (𝓝[{z : ℂ | 0 < z.im}] (finitePole b)) (𝓝 c) := by
  have hlead : (finitePolePolynomial d b (finitePole b)).coeff 4 ≠ 0 := by
    rw [finite_pole_coefficient_four]
    cases b <;> norm_num [finitePole]
  have hne : ∀ᶠ z in 𝓝 (finitePole b), (finitePolePolynomial d b z).coeff 4 ≠ 0 :=
    (finite_pole_coefficient_continuous d b 4).continuousAt.eventually (isOpen_ne.mem_nhds hlead)
  have hd : ∀ᶠ z in 𝓝 (finitePole b), (finitePolePolynomial d b z).natDegree = 4 := by
    filter_upwards [hne] with z hz
    exact natDegree_eq_of_le_of_coeff_ne_zero (finite_pole_degree_le d b z) hz
  have ha : finitePole b ∈ closure {z : ℂ | 0 < z.im} := by
    cases b
    · simpa only [finitePole,Bool.false_eq_true,ite_false,Complex.ofReal_zero] using real_mem_closure_upper 0
    · simpa only [finitePole,ite_true,Complex.ofReal_one] using real_mem_closure_upper 1
  apply polynomial_section_limit (convex_halfSpace_im_gt 0) ha
    ((continuousOn_id.sub continuousOn_const).mul hc)
    (fun i hi => (finite_pole_coefficient_continuous d b i).continuousAt) hlead hd
  filter_upwards [self_mem_nhdsWithin] with z hz
  change (finitePolePolynomial d b z).eval ((z-finitePole b)*r z) = 0
  rw [finite_pole_rescaling,hr z hz,mul_zero]
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked


