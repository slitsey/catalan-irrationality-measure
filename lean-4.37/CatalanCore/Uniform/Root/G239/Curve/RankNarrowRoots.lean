module
public import CatalanCore.Uniform.Root.G239.Curve.RankNarrowFamily
public import CatalanCore.Uniform.Root.G239.Curve.RankAnchorDefs
public import CatalanCore.Uniform.Root.G239.Curve.BranchRealRoots
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RankAnchors
open AlgebraicData
theorem exists_narrow_branch_root (t : NodeParameter) (i : Fin 3) :
    ∃ r ∈ Set.Ioo (rankLower i) (rankUpper i), (familyData t).branchPolynomial.eval (r : ℂ)=0 := by
  have h0 : ∀ r ∈ Set.Icc (rankLower i) (rankUpper i), r ≠ 0 := by
    intro r hr he
    rw [he] at hr
    fin_cases i <;> norm_num [rankLower,rankUpper] at hr
  have h1 : ∀ r ∈ Set.Icc (rankLower i) (rankUpper i), r ≠ 1 := by
    intro r hr he
    rw [he] at hr
    fin_cases i <;> norm_num [rankLower,rankUpper] at hr
  have hc : (familyData t).branchDiscriminant (rankLower i)*
      (familyData t).branchDiscriminant (rankUpper i) < 0 := by
    fin_cases i
    · exact mul_neg_of_pos_of_neg (family_narrow_sign0 t) (family_narrow_sign1 t)
    · exact mul_neg_of_neg_of_pos (family_narrow_sign2 t) (family_narrow_sign3 t)
    · exact mul_neg_of_neg_of_pos (family_narrow_sign4 t) (family_narrow_sign5 t)
  obtain ⟨r,hr,hz⟩ := (familyData t).exists_bracketed_delta_root (rankLower i) (rankUpper i)
    (by fin_cases i <;> norm_num [rankLower,rankUpper]) h0 h1 hc
  exact ⟨r,hr,((familyData t).branchPolynomial_zero_iff r
    (by exact_mod_cast h0 r ⟨hr.1.le,hr.2.le⟩)
    (by exact_mod_cast h1 r ⟨hr.1.le,hr.2.le⟩)).mpr hz⟩

theorem branchRoot_narrow_bracket (t : NodeParameter) (i : Fin 3) :
    branchRoot t (rankIndex i) ∈ Set.Ioo (rankLower i) (rankUpper i) := by
  obtain ⟨r,hr,hz⟩ := exists_narrow_branch_root t i
  rcases family_branch_real_zero t r hz with ⟨j,rfl⟩ | he
  · have hj := branchRoot_bracket t j
    have hij : j = rankIndex i := by
      fin_cases i <;> fin_cases j <;>
        norm_num [rankIndex,rankLower,rankUpper,familyBranchLower,familyBranchUpper] at hr hj ⊢ <;>
        linarith
    simpa only [← hij] using hr
  · obtain ⟨hca0,hca1⟩ := familyData_ca_bounds t
    rw [he] at hr
    fin_cases i <;> norm_num [rankLower,rankUpper] at hr <;> linarith
#print axioms branchRoot_narrow_bracket
end CatalanCore.Uniform.Root.G239.Curve.RankAnchors
