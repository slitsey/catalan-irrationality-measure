module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.Rank
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RealGerms
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric

theorem realRootRank_eq_index_count {P : Parameters} (d : AlgebraicData P) (x b : ℝ)
    (r : Fin 4 → ℂ) (hi : Function.Injective r)
    (hr : ∀ w : ℂ, d.G w x = 0 ↔ ∃ i, r i = w) :
    realRootRank d x b = Set.ncard {i : Fin 4 | (r i).im = 0 ∧ (r i).re < b} := by
  simpa only [realRootRank,RealRootRankCore.realRootRank] using
    RealRootRankCore.realRootRank_eq_index_count d x b r hi hr
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
