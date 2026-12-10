module
public import CatalanCore.Uniform.Root.G239.Curve.FamilyRowPoints
public import CatalanCore.Uniform.Root.G239.Curve.Fields
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyBox
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve Set

theorem family_negative_endpoint (t : NodeParameter) : (-19/20:ℝ)∈(familyEnds t).interval 2 := by
  have hr := familyEnds_regular t
  rcases (familyEnds t).order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  have hq := branchPolynomial_zero_of_regular_end _ hr (familyEnds t).cb (by simp)
    (by linarith) (by linarith) (by linarith)
  change (-1:ℝ)< -19/20 ∧ (-19/20:ℝ)<(familyEnds t).cb
  constructor
  · norm_num
  · rcases family_branch_real_zero t _ hq with ⟨i,he⟩ | he
    · have hh := branchRoot_bracket t i
      rw [← he] at hh
      fin_cases i <;> norm_num [familyBranchLower,familyBranchUpper] at hh <;> linarith
    · obtain ⟨hc,_⟩ := familyData_ca_bounds t
      linarith

theorem familyPrepared_ends_endpoint (t : NodeParameter) : (familyPrepared t).ends=familyEnds t :=
  (Classical.choose_spec (exists_prepared (familyData t) (familyEnds t) (familyEnds_regular t))).2

theorem family_yw_real_coarse (t : NodeParameter) : 11/20<(familyData t).yw.re ∧ (familyData t).yw.re<3/5 := by
  have hh := familyCoordinate_bound t 6
  change |(familyData t).yw.re-boxCentre 6|≤boxRadius 6 at hh
  have hcent : (11/20:ℝ)<boxCentre 6-boxRadius 6 ∧ boxCentre 6+boxRadius 6<(3/5:ℝ) := by
    norm_num [boxCentre,boxRadius,loopIndex,unitCentre,unitScale,familyDelta]
  have ha := abs_le.mp hh
  constructor <;> linarith [hcent.1,hcent.2]

theorem family_positive_endpoint (t : NodeParameter) : (1/2:ℝ)∈(familyEnds t).interval 4 := by
  have hr := familyEnds_regular t
  rcases (familyEnds t).order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  have hca := familyData_ca_bounds t
  have hq := branchPolynomial_zero_of_regular_end _ hr (familyEnds t).s₁ (by simp)
    (by linarith) (by linarith [hca.2,hr.ca_between.1]) (by linarith)
  change (familyEnds t).s₁<(1/2:ℝ) ∧ (1/2:ℝ)<(familyEnds t).s₂
  constructor
  · rcases family_branch_real_zero t _ hq with ⟨i,he⟩ | he
    · have hh := branchRoot_bracket t i
      rw [← he] at hh
      fin_cases i <;> norm_num [familyBranchLower,familyBranchUpper] at hh <;>
        linarith [hca.2,hr.ca_between.1]
    · linarith [hr.ca_between.1]
  · linarith [hr.ca_between.2]

theorem family_left_anchor (t : NodeParameter) : (-2:ℝ)∈(familyEnds t).interval 1 := by
  have hh := familyEnds_left_row_point t
  change (familyEnds t).uL<(-2:ℝ) ∧ (-2:ℝ)< -1
  constructor <;> linarith [hh.1]

theorem family_cb_le_half (t : NodeParameter) : (familyEnds t).cb≤(1/2:ℝ) := by
  linarith [(familyEnds t).order.2.2.1]

#print axioms family_positive_endpoint
#print axioms family_negative_endpoint
#print axioms family_yw_real_coarse
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
