module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Defs
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

/-- The sign of a real quadratic sheet's marked logarithm is determined by
its radical sign, on either side of the node band. -/
 theorem quadratic_ratio_lt_one {n y : ℝ} (hn : n < 0) (hy : 0 < y)
    (hE : n^2-y^2 ≠ 0) : (n+y)^2/|n^2-y^2| < 1 := by
  have ha : 0 < |n^2-y^2| := abs_pos.mpr hE
  apply (div_lt_one ha).mpr
  rcases lt_or_gt_of_ne hE with he | he
  · rw [abs_of_neg he]
    have hny : 0 < n+y := by nlinarith
    nlinarith [mul_neg_of_neg_of_pos hn hny]
  · rw [abs_of_pos he]
    have hny : n+y < 0 := by nlinarith
    nlinarith [mul_neg_of_neg_of_pos hn hy, sq_pos_of_pos hy]

 theorem one_lt_quadratic_ratio {n y : ℝ} (hn : n < 0) (hy : y < 0)
    (hE : n^2-y^2 ≠ 0) : 1 < (n+y)^2/|n^2-y^2| := by
  have ha : 0 < |n^2-y^2| := abs_pos.mpr hE
  apply (one_lt_div ha).mpr
  rcases lt_or_gt_of_ne hE with he | he
  · rw [abs_of_neg he]
    nlinarith [mul_pos_of_neg_of_neg hn hy, sq_pos_of_neg hn]
  · rw [abs_of_pos he]
    nlinarith [mul_pos_of_neg_of_neg hn hy, sq_pos_of_neg hy]

#print axioms quadratic_ratio_lt_one
#print axioms one_lt_quadratic_ratio
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace
