module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityTubeControl
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityWF

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

def Affine.comparison (a : Affine) (env : List ℤ) (k : ℤ) (strict : Bool) : FrozenComparison :=
  match a.coord with
  | .physical => ⟨a.intercept.eval env - k, a.slope.eval env, a.offset.eval env, strict⟩
  | .reciprocal => ⟨a.slope.eval env, a.intercept.eval env - k, a.offset.eval env, strict⟩

def Affine.denominator (a : Affine) (n p : ℕ) : ℝ :=
  match a.coord with | .physical => n | .reciprocal => p

theorem Affine.denominator_pos (a : Affine) (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    0 < a.denominator n p := by
  cases hc : a.coord
  · simp only [Affine.denominator, hc]
    exact Nat.cast_pos.mpr hn
  · simp only [Affine.denominator, hc]
    exact Nat.cast_pos.mpr hp

theorem Affine.comparison_leading (a : Affine) (env : List ℤ) (k : ℤ) (strict : Bool)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    (a.comparison env k strict).leading n p =
      a.denominator n p * (a.cont env ((p : ℝ) / n) - (k : ℝ)) := by
  have hnne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hpne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  cases hc : a.coord <;>
    simp [Affine.comparison, FrozenComparison.leading, Affine.denominator, Affine.cont, hc, inv_div]
    <;> field_simp <;> ring

theorem Affine.comparison_discrete (a : Affine) (env : List ℤ) (k : ℤ) (strict : Bool)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    (a.comparison env k strict).leading n p + (a.comparison env k strict).offset =
      a.denominator n p * (a.disc env n p - (k : ℝ)) := by
  have hnne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hpne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  cases hc : a.coord <;>
    simp [Affine.comparison, FrozenComparison.leading, Affine.denominator, Affine.disc, hc]
    <;> field_simp <;> ring

theorem Affine.comparison_cont_holds (a : Affine) (env : List ℤ) (k : ℤ) (strict : Bool)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    (a.comparison env k strict).leadingHolds n p ↔
      if strict then (k : ℝ) < a.cont env ((p : ℝ) / n)
        else (k : ℝ) ≤ a.cont env ((p : ℝ) / n) := by
  have ht : (a.comparison env k strict).strict = strict := by
    cases hc : a.coord <;> simp [Affine.comparison, hc]
  simp only [FrozenComparison.leadingHolds, ht, a.comparison_leading env k strict n p hn hp]
  cases strict
  · exact (mul_nonneg_iff_of_pos_left (a.denominator_pos n p hn hp)).trans sub_nonneg
  · exact (mul_pos_iff_of_pos_left (a.denominator_pos n p hn hp)).trans sub_pos

theorem Affine.comparison_disc_holds (a : Affine) (env : List ℤ) (k : ℤ) (strict : Bool)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    (a.comparison env k strict).discreteHolds n p ↔
      if strict then (k : ℝ) < a.disc env n p else (k : ℝ) ≤ a.disc env n p := by
  have ht : (a.comparison env k strict).strict = strict := by
    cases hc : a.coord <;> simp [Affine.comparison, hc]
  simp only [FrozenComparison.discreteHolds, ht, a.comparison_discrete env k strict n p hn hp]
  cases strict
  · exact (mul_nonneg_iff_of_pos_left (a.denominator_pos n p hn hp)).trans sub_nonneg
  · exact (mul_pos_iff_of_pos_left (a.denominator_pos n p hn hp)).trans sub_pos

theorem Affine.floor_comparison_tie (a : Affine) (env : List ℤ) (k : ℤ) (htie : a.FloorTie env) :
    (a.comparison env k false).ZeroTie := by
  intro ha hs
  cases hc : a.coord
  · have hs' : a.slope.eval env = 0 := by simpa [Affine.comparison, hc] using hs
    have ha' : a.intercept.eval env = (k : ℚ) := by
      have hz : a.intercept.eval env - (k : ℚ) = 0 := by simpa [Affine.comparison, hc] using ha
      exact sub_eq_zero.mp hz
    simpa [Affine.comparison, hc] using htie hs' ⟨k, ha'⟩
  · have hs' : a.slope.eval env = 0 := by simpa [Affine.comparison, hc] using ha
    have ha' : a.intercept.eval env = (k : ℚ) := by
      have hz : a.intercept.eval env - (k : ℚ) = 0 := by simpa [Affine.comparison, hc] using hs
      exact sub_eq_zero.mp hz
    simpa [Affine.comparison, hc] using htie hs' ⟨k, ha'⟩

theorem Affine.guard_comparison_tie (a : Affine) (env : List ℤ) (strict : Bool)
    (htie : a.GuardTie env strict) : (a.comparison env 0 strict).ZeroTie := by
  intro ha hs
  cases hc : a.coord
  · have hs' : a.slope.eval env = 0 := by simpa [Affine.comparison, hc] using hs
    have ha' : a.intercept.eval env = 0 := by simpa [Affine.comparison, hc] using ha
    simpa [Affine.comparison, hc] using htie hs' ha'
  · have hs' : a.slope.eval env = 0 := by simpa [Affine.comparison, hc] using ha
    have ha' : a.intercept.eval env = 0 := by simpa [Affine.comparison, hc] using hs
    simpa [Affine.comparison, hc] using htie hs' ha'

theorem Affine.threshold_control (a : Affine) (env : List ℤ) (k : ℤ) (strict : Bool)
    (htie : (a.comparison env k strict).ZeroTie) :
    TubeControl (fun n p => 0 < n → 0 < p →
      ((if strict then (k : ℝ) < a.disc env n p else (k : ℝ) ≤ a.disc env n p) ↔
        if strict then (k : ℝ) < a.cont env ((p : ℝ) / n)
          else (k : ℝ) ≤ a.cont env ((p : ℝ) / n))) := by
  have hc : TubeControl (fun n p =>
      (a.comparison env k strict).discreteHolds n p ↔
        (a.comparison env k strict).leadingHolds n p) :=
    (a.comparison env k strict).eventually_stable htie
  apply hc.imp
  intro n p h hn hp
  exact (a.comparison_disc_holds env k strict n p hn hp).symm.trans
    (h.trans (a.comparison_cont_holds env k strict n p hn hp))

#print axioms Affine.threshold_control

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
