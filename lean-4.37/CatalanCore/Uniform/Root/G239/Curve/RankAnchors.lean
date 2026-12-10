module
public import CatalanCore.Uniform.Root.G239.Curve.RankAnchorDefs
public import CatalanCore.Uniform.Root.G239.Curve.RankBallMeaning
public import CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanks.PhysicalExtremal
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RankAnchors
/-- The colliding pair is extremal at uL, cb and m₂, uniformly in the family. -/
theorem family_rank_anchor (t : NodeParameter) (i : Fin 3) :
    0 < GeometryCountsRanksProof.rankQ (familyData t) (branchRoot t (rankIndex i)) ∧
    0 < GeometryCountsRanksProof.rankS (familyData t) (branchRoot t (rankIndex i)) (rankSign i) := by
  exact family_rank_anchor_proof t i
#print axioms family_rank_anchor
end CatalanCore.Uniform.Root.G239.Curve.RankAnchors
