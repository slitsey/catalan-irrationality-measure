module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RankCount
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.IntervalRegular
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem real_root_rank_eventually {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {J : Set ℝ} {x : ℝ}
    (hxI : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca)
    (r : ℝ → ℝ) (hc : ContinuousWithinAt r J x) (hroot : ∀ t ∈ J, d.G (r t) t = 0)
    (hx : x ∈ J) : ∀ᶠ t in 𝓝[J] x, realRootRank d t (r t) = realRootRank d x (r x) := by
  obtain ⟨_,_,_,_,_,_,hx1,hxm⟩ := interval_away_ends e I hxI
  have hd := h.degree x (by exact_mod_cast hx0) (by exact_mod_cast hx1) (by exact_mod_cast hxm)
  simpa only [realRootRank,RealRootRankCore.realRootRank] using
    RealRootRankCore.real_root_rank_eventually d hd (real_interval_separable h I hxI hx0 hxca)
      r hc hroot hx
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
