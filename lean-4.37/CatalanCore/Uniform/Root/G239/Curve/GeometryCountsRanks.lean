module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryEnds
public import CatalanCore.Uniform.Root.G239.Curve.BranchExhaustion
public import CatalanCore.Uniform.Root.G239.Curve.RealNodeUnique
public import CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanks.Counts
public import CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanks.Ranks
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData
structure FamilyCountsRanks (d : AlgebraicData CatalanCore.GNV.g239)
    (e : CatalanCore.Uniform.Decay.Machine.RH.Ends) : Prop where
  real_root_counts : ∀ I : Fin 9, ∀ x ∈ e.interval I, x ≠ 0 → x ≠ d.ca →
    Set.ncard {y : ℝ | d.G y x = 0} = (![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I
  rank_uL : ∃ y : ℝ, d.G y e.uL = 0 ∧ d.Gy y e.uL = 0 ∧
    ∀ r : ℝ, d.G r e.uL = 0 → y ≤ r
  rank_cb : ∃ y : ℝ, d.G y e.cb = 0 ∧ d.Gy y e.cb = 0 ∧
    ∀ r : ℝ, d.G r e.cb = 0 → r ≤ y
  rank_m₂ : ∃ y : ℝ, d.G y e.m₂ = 0 ∧ d.Gy y e.m₂ = 0 ∧
    ∀ r : ℝ, d.G r e.m₂ = 0 → r ≤ y

theorem family_counts_ranks (t : NodeParameter) :
    FamilyCountsRanks (familyData t) (geometryEnds t) := by
  refine ⟨GeometryCountsRanksProof.family_real_root_counts t,?_,?_,?_⟩
  · simpa [geometryEnds,RankAnchors.rankIndex] using GeometryCountsRanksProof.family_marked_extrema t 0
  · simpa [geometryEnds,RankAnchors.rankIndex] using GeometryCountsRanksProof.family_marked_extrema t 1
  · simpa [geometryEnds,RankAnchors.rankIndex] using GeometryCountsRanksProof.family_marked_extrema t 2
end CatalanCore.Uniform.Root.G239.Curve

