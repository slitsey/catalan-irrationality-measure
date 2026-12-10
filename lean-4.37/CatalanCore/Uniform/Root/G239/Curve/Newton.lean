module

public import CatalanCore.Uniform.Root.G239.Curve.Quartic

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

/-- The residual controls the error to the selected exact sheet. -/
theorem root_error_of_newton_contraction
    (Q : ℂ → ℂ) (v d y : ℂ) (r : ℝ) (K : NNReal)
    (hr : 0 ≤ r) (hK : K < 1)
    (hLip : LipschitzOnWith K (fun z => z - Q z / d) (Metric.closedBall v r))
    (hy : y ∈ Metric.closedBall v r) (hzero : Q y = 0) :
    ‖y - v‖ ≤ ‖Q v / d‖ / (1 - (K : ℝ)) := by
  have hv : v ∈ Metric.closedBall v r := by simpa using hr
  have hdist := hLip.dist_le_mul y hy v hv
  have ht : dist y v ≤ (K : ℝ) * dist y v + ‖Q v / d‖ := by
    calc
      dist y v ≤ dist y (v - Q v / d) + dist (v - Q v / d) v :=
        dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist y v + ‖Q v / d‖ := by
        simpa [hzero] using add_le_add_right hdist (dist (v - Q v / d) v)
  have hlt : (K : ℝ) < 1 := by exact_mod_cast hK
  have hpos : 0 < 1 - (K : ℝ) := sub_pos.mpr hlt
  rw [← dist_eq_norm, le_div_iff₀ hpos]
  nlinarith

/-- Two roots in the same contraction disc coincide. -/
theorem root_unique_of_newton_contraction
    (Q : ℂ → ℂ) (v d y z : ℂ) (r : ℝ) (K : NNReal)
    (hK : K < 1)
    (hLip : LipschitzOnWith K (fun u => u - Q u / d) (Metric.closedBall v r))
    (hy : y ∈ Metric.closedBall v r) (hz : z ∈ Metric.closedBall v r)
    (hQy : Q y = 0) (hQz : Q z = 0) : y = z := by
  have hdist := hLip.dist_le_mul y hy z hz
  simp only [hQy, hQz, zero_div, sub_zero] at hdist
  have hlt : (K : ℝ) < 1 := by exact_mod_cast hK
  have hn := dist_nonneg (x := y) (y := z)
  have : dist y z = 0 := by nlinarith
  exact dist_eq_zero.mp this

#print axioms root_error_of_newton_contraction
#print axioms root_unique_of_newton_contraction

end CatalanCore.Uniform.Root.G239.Curve
