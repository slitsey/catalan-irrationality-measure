module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RankLocal
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem real_root_rank_constant {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {J : Set ℝ} (hJ : Convex ℝ J)
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0) (hJca : ∀ x ∈ J, x ≠ d.ca)
    (r : ℝ → ℝ) (hc : ContinuousOn r J) (hr : ∀ x ∈ J, d.G (r x) x = 0)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) : realRootRank d x (r x) = realRootRank d y (r y) := by
  have hd (t : ℝ) (ht : t ∈ J) : (d.GPolynomial t).natDegree = 4 := by
    obtain ⟨_,_,_,_,_,_,ht1,htm⟩ := interval_away_ends e I (hJI ht)
    exact h.degree t (by exact_mod_cast hJ0 t ht) (by exact_mod_cast ht1) (by exact_mod_cast htm)
  simpa only [realRootRank,RealRootRankCore.realRootRank] using
    RealRootRankCore.real_root_rank_constant_core d hJ hd
      (fun t ht => real_interval_separable h I (hJI ht) (hJ0 t ht) (hJca t ht)) r hc hr hx hy
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
