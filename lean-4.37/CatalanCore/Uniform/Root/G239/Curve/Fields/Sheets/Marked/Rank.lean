module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.UpperFields
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open CatalanMeasure.Parametric
noncomputable def realRootRank {P : Parameters} (d : AlgebraicData P) (x y : ℝ) : ℕ :=
  Set.ncard {r : ℝ | d.G r x = 0 ∧ r < y}
/- The rank of a continuous real root is constant along an interval of the real line:
real_root_rank_constant h I J hJ hJinterval hJzero hJca r hcont hroot x hx y hy :
  realRootRank d x (r x) = realRootRank d y (r y).
Here J is a convex subset of e.interval I avoiding 0 and d.ca; r is a continuous real
root on J. All regularity of the polynomial follows from QuarticRegular h.
-/
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
