module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open scoped BigOperators

/-- Endpoints of a closed rational enclosure of an independently specified real value. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ

/-- The number in this predicate is the true value on the exact marked curve. -/
def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def RatInterval.valid (I : RatInterval) : Bool := decide (I.lo ≤ I.hi)

def RatInterval.strictPositive (I : RatInterval) : Bool := decide (0 < I.lo)

def RatInterval.strictNegative (I : RatInterval) : Bool := decide (I.hi < 0)

def RatInterval.excludesZero (I : RatInterval) : Bool := I.strictPositive || I.strictNegative

theorem RatInterval.pos_of_strictPositive {I : RatInterval} {x : ℝ}
    (checked : I.strictPositive = true) (hx : I.Contains x) : 0 < x :=
  (Rat.cast_pos.mpr (of_decide_eq_true checked)).trans_le hx.1

theorem RatInterval.neg_of_strictNegative {I : RatInterval} {x : ℝ}
    (checked : I.strictNegative = true) (hx : I.Contains x) : x < 0 :=
  hx.2.trans_lt (Rat.cast_lt_zero.mpr (of_decide_eq_true checked))

theorem RatInterval.ne_zero_of_excludesZero {I : RatInterval} {x : ℝ}
    (checked : I.excludesZero = true) (hx : I.Contains x) : x ≠ 0 :=
  (Bool.or_eq_true_iff.mp checked).elim
    (fun h ↦ (RatInterval.pos_of_strictPositive h hx).ne')
    (fun h ↦ (RatInterval.neg_of_strictNegative h hx).ne)

def RatInterval.point (x : ℚ) : RatInterval := ⟨x, x⟩

theorem RatInterval.contains_point (x : ℚ) : (RatInterval.point x).Contains (x : ℝ) :=
  ⟨le_rfl, le_rfl⟩

def RatInterval.scale (r : ℚ) (I : RatInterval) : RatInterval :=
  if 0 ≤ r then ⟨r * I.lo, r * I.hi⟩ else ⟨r * I.hi, r * I.lo⟩

theorem RatInterval.contains_scale {I : RatInterval} {x : ℝ} (hx : I.Contains x)
    (r : ℚ) : (I.scale r).Contains ((r : ℝ) * x) := by
  unfold RatInterval.scale
  split
  · rename_i hr
    have hr' : (0 : ℝ) ≤ (r : ℝ) := Rat.cast_nonneg.mpr hr
    exact ⟨by simpa using mul_le_mul_of_nonneg_left hx.1 hr',
      by simpa using mul_le_mul_of_nonneg_left hx.2 hr'⟩
  · rename_i hr
    have hr' : (r : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (le_of_not_ge hr)
    exact ⟨by simpa using mul_le_mul_of_nonpos_left hx.2 hr',
      by simpa using mul_le_mul_of_nonpos_left hx.1 hr'⟩

def RatInterval.sub (I J : RatInterval) : RatInterval := ⟨I.lo - J.hi, I.hi - J.lo⟩

theorem RatInterval.contains_sub {I J : RatInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.sub J).Contains (x - y) :=
  ⟨by simpa [RatInterval.sub] using sub_le_sub hx.1 hy.2,
    by simpa [RatInterval.sub] using sub_le_sub hx.2 hy.1⟩

def RatInterval.sum {ι : Type*} [Fintype ι] (I : ι → RatInterval) : RatInterval :=
  ⟨∑ i, (I i).lo, ∑ i, (I i).hi⟩

theorem RatInterval.contains_sum {ι : Type*} [Fintype ι] {I : ι → RatInterval}
    {x : ι → ℝ} (hx : ∀ i, (I i).Contains (x i)) :
    (RatInterval.sum I).Contains (∑ i, x i) :=
  ⟨by simpa only [RatInterval.sum, Rat.cast_sum] using Finset.sum_le_sum (fun i _ ↦ (hx i).1),
    by simpa only [RatInterval.sum, Rat.cast_sum] using Finset.sum_le_sum (fun i _ ↦ (hx i).2)⟩

def RatInterval.magnitude (I : RatInterval) : ℚ := max |I.lo| |I.hi|

theorem RatInterval.magnitude_nonneg (I : RatInterval) : 0 ≤ I.magnitude :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem RatInterval.abs_le_magnitude {I : RatInterval} {x : ℝ} (hx : I.Contains x) :
    |x| ≤ (I.magnitude : ℝ) := by
  apply abs_le.mpr
  constructor
  · have h : -(I.magnitude : ℝ) ≤ (I.lo : ℝ) := by
      exact_mod_cast (neg_le_of_abs_le (le_max_left |I.lo| |I.hi|))
    exact h.trans hx.1
  · have h : (I.hi : ℝ) ≤ (I.magnitude : ℝ) := by
      exact_mod_cast ((le_abs_self I.hi).trans (le_max_right |I.lo| |I.hi|))
    exact hx.2.trans h

end CatalanCore.Uniform.Decay.CurveSign
