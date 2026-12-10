module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# DF05 proof wave, group B: the norm form of the one-variable contraction on a closed ball

`contraction_disc` is the pointwise statement used by `solveRoot?_sound`: `f` with derivative `f'` on a
closed ball `B(c₀, R)`, `d ≠ 0`, `‖1 - f'/d‖ ≤ q < 1` on the ball and `‖f c₀ / d‖ + qR ≤ R`. Then `f` has
exactly one zero `r` in the ball, it is simple, and `‖y - r‖ ≤ ‖f y / d‖ / (1 - q)` on the ball.
-/

namespace CatalanCore.Uniform.Decay.Machine.Eval

theorem contraction_disc {f f' : ℂ → ℂ} (hd : ∀ y, HasDerivAt f (f' y) y) {c₀ d : ℂ} {R q : ℝ}
    (hd0 : d ≠ 0) (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hder : ∀ η ∈ Metric.closedBall c₀ R, ‖1 - f' η / d‖ ≤ q)
    (hmap : ‖f c₀ / d‖ + q * R ≤ R) :
    ∃ r ∈ Metric.closedBall c₀ R, f r = 0 ∧ (∀ y ∈ Metric.closedBall c₀ R, f y = 0 → y = r) ∧
      (∀ y ∈ Metric.closedBall c₀ R, f y = 0 → f' y ≠ 0) ∧
      ∀ y ∈ Metric.closedBall c₀ R, ‖y - r‖ ≤ ‖f y / d‖ / (1 - q) := by
  let T : ℂ → ℂ := fun y => y - f y / d
  have hT : ∀ y, HasDerivAt T (1 - f' y / d) y := fun y => (hasDerivAt_id y).sub ((hd y).div_const d)
  have hconv : Convex ℝ (Metric.closedBall c₀ R) := convex_closedBall _ _
  have hcontr : ∀ y ∈ Metric.closedBall c₀ R, ∀ y' ∈ Metric.closedBall c₀ R,
      ‖T y - T y'‖ ≤ q * ‖y - y'‖ := by
    intro y hy y' hy'
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := T) (f' := fun η => 1 - f' η / d)
      (s := Metric.closedBall c₀ R) (fun η _ => (hT η).hasDerivWithinAt) (fun η hη => hder η hη)
      hconv hy' hy
  have hc0 : c₀ ∈ Metric.closedBall c₀ R := Metric.mem_closedBall_self hR
  have hmaps : ∀ y ∈ Metric.closedBall c₀ R, T y ∈ Metric.closedBall c₀ R := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    have h1 := hcontr y (by rwa [Metric.mem_closedBall, dist_eq_norm]) c₀ hc0
    have h2 : ‖T y - c₀‖ ≤ ‖T y - T c₀‖ + ‖T c₀ - c₀‖ := by
      have := norm_add_le (T y - T c₀) (T c₀ - c₀)
      simpa using this
    have h3 : ‖T c₀ - c₀‖ = ‖f c₀ / d‖ := by
      simp only [T]; rw [sub_sub_cancel_left, norm_neg]
    have h4 : q * ‖y - c₀‖ ≤ q * R := mul_le_mul_of_nonneg_left hy hq0
    linarith
  have hcomplete : CompleteSpace (Metric.closedBall c₀ R) :=
    (Metric.isClosed_closedBall (x := c₀) (ε := R)).completeSpace_coe
  let g : Metric.closedBall c₀ R → Metric.closedBall c₀ R := fun y => ⟨T y, hmaps y.1 y.2⟩
  have hg : ContractingWith q.toNNReal g := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal q hq0]; simpa using hq1
    · rw [Real.coe_toNNReal q hq0]
      simp only [Subtype.dist_eq, dist_eq_norm, g]
      exact hcontr _ x.2 _ y.2
  have hne : Nonempty (Metric.closedBall c₀ R) := ⟨⟨c₀, hc0⟩⟩
  set r : Metric.closedBall c₀ R := ContractingWith.fixedPoint g hg with hr
  have hfix : g r = r := ContractingWith.fixedPoint_isFixedPt (f := g) hg
  have hTr : T r.1 = r.1 := congrArg Subtype.val hfix
  have hfr : f r.1 = 0 := by
    have h2 : f r.1 / d = 0 := sub_eq_self.1 hTr
    rcases div_eq_zero_iff.1 h2 with h | h
    · exact h
    · exact absurd h hd0
  have hroot : ∀ y ∈ Metric.closedBall c₀ R, f y = 0 → y = r.1 := by
    intro y hy hfy
    have hTy : T y = y := by simp [T, hfy]
    have h1 := hcontr y hy r.1 r.2
    rw [hTy, hTr] at h1
    by_contra hne'
    have hpos : 0 < ‖y - r.1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
    nlinarith
  refine ⟨r.1, r.2, hfr, hroot, ?_, ?_⟩
  · intro y hy hfy hf'
    have := hder y hy
    rw [hf', zero_div, sub_zero, norm_one] at this
    linarith
  · intro y hy
    have h1 : ‖y - r.1‖ ≤ ‖y - T y‖ + ‖T y - T r.1‖ := by
      have := norm_add_le (y - T y) (T y - T r.1)
      have e : y - T y + (T y - T r.1) = y - r.1 := by rw [hTr]; ring
      rwa [e] at this
    have h2 := hcontr y hy r.1 r.2
    have h3 : ‖y - T y‖ = ‖f y / d‖ := by simp only [T]; rw [sub_sub_cancel]
    have h1q : 0 < 1 - q := by linarith
    rw [le_div_iff₀ h1q]
    nlinarith

end CatalanCore.Uniform.Decay.Machine.Eval

#print axioms CatalanCore.Uniform.Decay.Machine.Eval.contraction_disc
