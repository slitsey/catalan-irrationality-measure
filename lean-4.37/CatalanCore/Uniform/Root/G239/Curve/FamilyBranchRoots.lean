module
public import CatalanCore.Uniform.Root.G239.Curve.FamilyGeometrySigns
public import CatalanCore.Uniform.Root.G239.Curve.GeometryBranchExistence
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData
noncomputable def familyBranchLower : Fin 6 → ℝ := ![(-5360325/1048577 : ℝ),(-523237/1048577 : ℝ),(6499/1048577 : ℝ),(1048515/1048577 : ℝ),(61683/61681 : ℝ),(5513419/1048577 : ℝ)]
noncomputable def familyBranchUpper : Fin 6 → ℝ := ![(-5359277/1048577 : ℝ),(-30717/61681 : ℝ),(6523/1048577 : ℝ),(1048539/1048577 : ℝ),(1048627/1048577 : ℝ),(5515515/1048577 : ℝ)]
theorem family_branch_roots (t : NodeParameter) :
    ∃ r : Fin 6 → ℝ, ∀ i, r i∈Set.Ioo (familyBranchLower i) (familyBranchUpper i) ∧
      (familyData t).deltaPolynomial.eval (r i : ℂ)=0 := by
  have hh : ∀ i : Fin 6, ∃ r∈Set.Ioo (familyBranchLower i) (familyBranchUpper i),
      (familyData t).deltaPolynomial.eval (r : ℂ)=0 := by
    intro i
    fin_cases i
    · apply exists_bracketed_delta_root (familyData t)
      · norm_num [familyBranchLower,familyBranchUpper]
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · exact mul_neg_of_pos_of_neg (familyGeometrySign000 t) (familyGeometrySign001 t)
    · apply exists_bracketed_delta_root (familyData t)
      · norm_num [familyBranchLower,familyBranchUpper]
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · exact mul_neg_of_neg_of_pos (familyGeometrySign002 t) (familyGeometrySign003 t)
    · apply exists_bracketed_delta_root (familyData t)
      · norm_num [familyBranchLower,familyBranchUpper]
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · exact mul_neg_of_pos_of_neg (familyGeometrySign004 t) (familyGeometrySign005 t)
    · apply exists_bracketed_delta_root (familyData t)
      · norm_num [familyBranchLower,familyBranchUpper]
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · exact mul_neg_of_neg_of_pos (familyGeometrySign006 t) (familyGeometrySign007 t)
    · apply exists_bracketed_delta_root (familyData t)
      · norm_num [familyBranchLower,familyBranchUpper]
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · exact mul_neg_of_pos_of_neg (familyGeometrySign008 t) (familyGeometrySign009 t)
    · apply exists_bracketed_delta_root (familyData t)
      · norm_num [familyBranchLower,familyBranchUpper]
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · intro z hz he
        subst z
        norm_num [familyBranchLower,familyBranchUpper] at hz
      · exact mul_neg_of_neg_of_pos (familyGeometrySign010 t) (familyGeometrySign011 t)
  choose r hr using hh
  exact ⟨r,hr⟩

#print axioms family_branch_roots
end CatalanCore.Uniform.Root.G239.Curve
