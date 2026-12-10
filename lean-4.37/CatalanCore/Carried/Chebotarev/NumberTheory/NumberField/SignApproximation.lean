/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

set_option autoImplicit true

public section

open NumberField NumberField.InfinitePlace

namespace NumberField

variable {K : Type*} [Field K]

section

variable [NumberField K]


end

/-- **A family of targets of absolute value one with prescribed signs.**  For any prescribed sign
at each real place of a number field there is a family `b`, one element of `K` for each infinite
place, whose entry at `v` has absolute value one at `v` and whose entry at a real place `w` has
there exactly the prescribed sign.

This is the family that weak approximation at the infinite places is aimed at: an approximation
to within `1` is nonzero by `NumberField.InfinitePlace.ne_zero_of_apply_sub_lt`, and
`NumberField.InfinitePlace.IsReal.mul_pos_of_apply_sub_lt` turns it into a sign prescription. -/
theorem exists_forall_apply_eq_one_and_embedding_of_isReal_eq
    (s : {w : InfinitePlace K // w.IsReal} → ℤˣ) :
    ∃ b : InfinitePlace K → K, (∀ v : InfinitePlace K, v (b v) = 1) ∧
      ∀ w : {w : InfinitePlace K // w.IsReal},
        embedding_of_isReal w.property (b w.val) = ((s w : ℤ) : ℝ) := by
  classical
  refine ⟨fun v => if h : v.IsReal then ((s ⟨v, h⟩ : ℤ) : K) else 1, fun v => ?_,
    fun w => by simp [w.property]⟩
  by_cases h : v.IsReal
  · rcases Int.units_eq_one_or (s ⟨v, h⟩) with hs | hs <;> simp [h, hs, coe_apply]
  · simp [h]

/-- **An approximation of a target has the sign of that target.**  At a real place `w`, an element
`x` closer to `y` than `y` is to `0`, as measured by `w`, has the same sign as `y` under the real
embedding at `w`.

Together with `NumberField.exists_forall_apply_eq_one_and_embedding_of_isReal_eq` this is the whole
archimedean content of a sign prescription: everything else is the approximation itself. -/
theorem InfinitePlace.IsReal.mul_pos_of_apply_sub_lt {w : InfinitePlace K} (hw : w.IsReal)
    {x y : K} (h : w (x - y) < w y) :
    0 < embedding_of_isReal hw y * embedding_of_isReal hw x := by
  simp only [← norm_embedding_of_isReal hw, map_sub, Real.norm_eq_abs] at h
  cases abs_cases (embedding_of_isReal hw x - embedding_of_isReal hw y) <;>
    cases abs_cases (embedding_of_isReal hw y) <;> nlinarith

/-- An element closer to `y` than `y` is to `0`, as measured by an infinite place, is nonzero. -/
theorem InfinitePlace.ne_zero_of_apply_sub_lt {w : InfinitePlace K} {x y : K}
    (h : w (x - y) < w y) : x ≠ 0 := by
  rintro rfl
  simp [coe_apply] at h

variable [NumberField K]



end NumberField
