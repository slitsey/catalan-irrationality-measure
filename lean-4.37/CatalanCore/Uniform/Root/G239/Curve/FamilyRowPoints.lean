module
public import CatalanCore.Uniform.Root.G239.Curve.Family
public import CatalanCore.Uniform.Root.G239.Curve.BranchRealRoots
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData Polynomial CatalanMeasure.Parametric CatalanCore.Uniform.Decay.Machine.RH

theorem branchPolynomial_zero_of_regular_end {P : Parameters} (d : AlgebraicData P)
    {e : Ends} (h : QuarticRegular d e) (a : ℝ)
    (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂])
    (h0 : a ≠ 0) (h1 : a ≠ 1) (hm : a ≠ -1) :
    d.branchPolynomial.eval (a : ℂ) = 0 := by
  obtain ⟨y,hy,hdy,_⟩ := h.simple_ends a ha
  apply (d.branchPolynomial_zero_iff _ (by exact_mod_cast h0) (by exact_mod_cast h1)).mpr
  exact d.deltaPolynomial_zero_of_multiple y a (by exact_mod_cast h0)
    (by exact_mod_cast h1) (by exact_mod_cast hm) hy hdy

theorem familyEnds_left_row_point (t : NodeParameter) :
    (familyEnds t).uL < (-3 : ℝ) ∧ (-3 : ℝ) < -1 := by
  have hr := familyEnds_regular t
  have ho := (familyEnds t).order
  have hq := branchPolynomial_zero_of_regular_end _ hr (familyEnds t).uL (by simp)
    (by linarith [ho.1]) (by linarith [ho.1]) (ne_of_lt ho.1)
  constructor
  · rcases family_branch_real_zero t _ hq with ⟨i,he⟩ | he
    · have hh := branchRoot_bracket t i
      rw [← he] at hh
      fin_cases i <;> norm_num [familyBranchLower,familyBranchUpper] at hh <;> linarith [ho.1]
    · obtain ⟨hc,_⟩ := familyData_ca_bounds t
      linarith [ho.1]
  · norm_num

theorem familyEnds_right_row_point (t : NodeParameter) :
    (familyEnds t).m₁ < (3 : ℝ) ∧ (3 : ℝ) < (familyEnds t).m₂ := by
  have hr := familyEnds_regular t
  have ho := (familyEnds t).order
  have h1 : 1 < (familyEnds t).m₁ := ho.2.2.2.2.2.2.1
  have h12 : (familyEnds t).m₁ < (familyEnds t).m₂ := ho.2.2.2.2.2.2.2
  have h2 : 1 < (familyEnds t).m₂ := h1.trans h12
  have hq1 := branchPolynomial_zero_of_regular_end _ hr (familyEnds t).m₁ (by simp)
    (by linarith) (ne_of_gt h1) (by linarith)
  have hq2 := branchPolynomial_zero_of_regular_end _ hr (familyEnds t).m₂ (by simp)
    (by linarith) (ne_of_gt h2) (by linarith)
  have h4 := branchRoot_bracket t 4
  have h5 := branchRoot_bracket t 5
  norm_num [familyBranchLower,familyBranchUpper] at h4 h5
  rcases family_branch_real_gt_one t _ hq1 h1 with he1 | he1
  all_goals rcases family_branch_real_gt_one t _ hq2 h2 with he2 | he2
  all_goals rw [he1,he2] at h12 ⊢
  all_goals constructor <;> linarith
#print axioms familyEnds_left_row_point
#print axioms familyEnds_right_row_point
end CatalanCore.Uniform.Root.G239.Curve
