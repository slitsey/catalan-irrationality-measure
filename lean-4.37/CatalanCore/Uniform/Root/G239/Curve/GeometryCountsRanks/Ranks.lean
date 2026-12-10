module

public import CatalanCore.Uniform.Root.G239.Curve.RankAnchors

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
open CatalanCore.Uniform.Root.G239.Curve

 theorem family_marked_extrema (t : NodeParameter) (i : Fin 3) :
    ∃ y : ℝ, (familyData t).G y (branchRoot t (RankAnchors.rankIndex i))=0 ∧
      (familyData t).Gy y (branchRoot t (RankAnchors.rankIndex i))=0 ∧
      ∀ r : ℝ, (familyData t).G r (branchRoot t (RankAnchors.rankIndex i))=0 →
        if i=0 then y≤r else r≤y := by
  have hσ : (RankAnchors.rankSign i)^2=1 := by fin_cases i <;> norm_num [RankAnchors.rankSign]
  obtain ⟨y,hy,hdy,hrank⟩ := branch_extremal t (RankAnchors.rankIndex i)
    (RankAnchors.rankSign i) hσ (RankAnchors.family_rank_anchor t i).1
    (RankAnchors.family_rank_anchor t i).2
  refine ⟨y,hy,hdy,?_⟩
  fin_cases i <;> simpa [RankAnchors.rankSign,neg_sub,sub_nonpos] using hrank

#print axioms family_marked_extrema
end CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
