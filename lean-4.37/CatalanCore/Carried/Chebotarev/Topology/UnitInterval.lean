/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UnitInterval

set_option autoImplicit true

public section

namespace unitInterval


namespace Partition




end Partition



end unitInterval

open Filter Set Topology

namespace Set


end Set

namespace Set.Icc




end Set.Icc

/-! ### Equal subdivisions of the unit interval -/

namespace unitInterval








/-- The index of the arc containing a point `s` of the unit interval, `⌊r s⌋`, except that the
end point `1` belongs to the last arc. -/
noncomputable def arcIndex (r : ℕ) (s : I) : ℕ :=
  min ⌊(r : ℝ) * s⌋₊ (r - 1)



theorem arcIndex_lt {r : ℕ} (hr : 0 < r) (s : I) : arcIndex r s < r :=
  (min_le_right _ _).trans_lt (Nat.sub_lt hr one_pos)

theorem arcIndex_le_mul (r : ℕ) (s : I) : (arcIndex r s : ℝ) ≤ r * s :=
  (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by have := s.property.1; positivity))

theorem mul_le_arcIndex_add_one {r : ℕ} (hr : 0 < r) (s : I) :
    (r : ℝ) * s ≤ arcIndex r s + 1 := by
  rcases le_total ⌊(r : ℝ) * s⌋₊ (r - 1) with h | h
  · rw [arcIndex, min_eq_left h]
    exact (Nat.lt_floor_add_one _).le
  · rw [arcIndex, min_eq_right h]
    push_cast [Nat.cast_sub hr]
    simpa using mul_le_of_le_one_right (Nat.cast_nonneg r) s.property.2








end unitInterval
