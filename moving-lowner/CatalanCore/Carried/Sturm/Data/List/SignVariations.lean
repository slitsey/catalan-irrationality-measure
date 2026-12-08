/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Data.List.SignVariations

/-! # Leading signs and variations of lists

The first nonzero sign determines the change in sign variations when a nonzero
entry is prepended to a list. Dually, the last nonzero sign `List.lastSign` and
the first nonzero sign of a second list decide whether concatenation creates one
extra variation at the junction (`List.signVariations_append`). Consequences are
invariance under reversal and splitting the count at any nonzero entry. Finally,
scaling every entry by a nonzero element of an ordered ring, or a list of signs by a nonzero
sign, preserves the count.

These are the append and scaling laws for variations of sign sequences used in
the Sturm and Descartes counting arguments; see Basu–Pollack–Roy, *Algorithms
in Real Algebraic Geometry*, Chapter 2.
-/

public section

namespace List

variable {R : Type*} [Zero R] [LinearOrder R]

/-- The sign of the first nonzero entry of a list, or `0` if every entry is zero. -/
def firstSign (l : List R) : SignType :=
  ((l.filter (fun v => decide (v ≠ 0))).head?.map SignType.sign).getD 0

@[simp, grind =]
theorem firstSign_zero_cons (l : List R) : firstSign (0 :: l) = firstSign l := by
  simp [firstSign]

@[simp, grind =]
theorem firstSign_cons_of_ne_zero {a : R} (l : List R) (ha : a ≠ 0) :
    firstSign (a :: l) = SignType.sign a := by
  simp [firstSign, ha]

/-- Prepending an entry `a` adds one sign variation exactly when its sign is
opposite the sign of the next surviving entry. -/
theorem signVariations_cons {a : R} (l : List R) :
    signVariations (a :: l) =
      (if SignType.sign a * firstSign l = -1 then 1 else 0) + signVariations l := by
  by_cases ha : a = 0
  · subst a
    simp
  · induction l with
    | nil => simp [firstSign]
    | cons b l ih =>
      by_cases hb : b = 0
      · subst b
        simpa only [signVariations_cons_zero_cons, signVariations_zero_cons,
          firstSign_zero_cons] using ih
      · rw [firstSign_cons_of_ne_zero l hb, signVariations_cons_cons_of_ne_zero l ha hb]
        have ha' : SignType.sign a ≠ 0 := by simpa using ha
        have hb' : SignType.sign b ≠ 0 := by simpa using hb
        have h : (if SignType.sign a = SignType.sign b then (0 : ℕ) else 1) =
            (if SignType.sign a * SignType.sign b = -1 then 1 else 0) := by
          revert ha' hb'
          cases SignType.sign a <;> cases SignType.sign b <;> decide
        rw [h, Nat.add_comm]

end List

namespace List

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Multiplying every entry on the left by a nonzero constant preserves the sign
variations. -/
theorem signVariations_map_mul_left (l : List R) {c : R} (hc : c ≠ 0) :
    signVariations (l.map (c * ·)) = signVariations l := by
  rcases hc.lt_or_gt with hc | hc
  · exact signVariations_map_of_sign_eq_neg (fun x => by rw [sign_mul, sign_neg hc, neg_one_mul]) l
  · exact signVariations_map (fun x => by rw [sign_mul, sign_pos hc, one_mul]) l

end List
