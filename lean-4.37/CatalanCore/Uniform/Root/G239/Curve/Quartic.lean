module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

/-- The exact Taylor expansion used by the direct quartic check. -/
theorem quartic_taylor (a b c d e v u : ℂ) :
    a * (v + u) ^ 4 + b * (v + u) ^ 3 + c * (v + u) ^ 2 + d * (v + u) + e =
      (a * v ^ 4 + b * v ^ 3 + c * v ^ 2 + d * v + e) +
      (4 * a * v ^ 3 + 3 * b * v ^ 2 + 2 * c * v + d) * u +
      (6 * a * v ^ 2 + 3 * b * v + c) * u ^ 2 +
      (4 * a * v + b) * u ^ 3 + a * u ^ 4 := by
  ring

/-- A residual and a contraction bound give an exact root in one disc.
The derivative approximation `d` may be any nonzero complex number. -/
theorem exists_root_of_newton_contraction
    (Q : ℂ → ℂ) (v d : ℂ) (r : ℝ) (K : NNReal)
    (hr : 0 ≤ r) (hd : d ≠ 0) (hK : K < 1)
    (hLip : LipschitzOnWith K (fun z => z - Q z / d) (Metric.closedBall v r))
    (hres : ‖Q v / d‖ ≤ (1 - (K : ℝ)) * r) :
    ∃ y ∈ Metric.closedBall v r, Q y = 0 := by
  let F : ℂ → ℂ := fun z => z - Q z / d
  have hv : v ∈ Metric.closedBall v r := by simpa using hr
  have hFv : dist (F v) v = ‖Q v / d‖ := by
    simp [F, dist_eq_norm]
  have hmaps : Set.MapsTo F (Metric.closedBall v r) (Metric.closedBall v r) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    calc
      dist (F z) v ≤ dist (F z) (F v) + dist (F v) v := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist z v + (1 - (K : ℝ)) * r :=
        add_le_add (hLip.dist_le_mul z hz v hv) (hFv ▸ hres)
      _ ≤ (K : ℝ) * r + (1 - (K : ℝ)) * r := by gcongr
      _ = r := by ring
  have hcontract : ContractingWith K (hmaps.restrict F _ _) :=
    ⟨hK, hmaps.lipschitzOnWith_iff_restrict.mp hLip⟩
  obtain ⟨y, hy, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
      hcontract hv (edist_ne_top _ _)
  refine ⟨y, hy, ?_⟩
  have heq : y - Q y / d = y := hfix
  have hzero : Q y / d = 0 := by linear_combination -heq
  exact (div_eq_zero_iff).mp hzero |>.resolve_right hd

#print axioms quartic_taylor
#print axioms exists_root_of_newton_contraction

end CatalanCore.Uniform.Root.G239.Curve
