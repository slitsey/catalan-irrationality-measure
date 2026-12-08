module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

public section

/-! The challenge statements for Löwner determinants with moving poles. Proof placeholders are
intentional; the complete proofs are supplied separately in SolutionMovingLowner. -/

namespace MovingLowner

/-- `ψ'(a/5) + v π²` for every rational `v`: the plane of `ψ'(a/5)` and `π²`. -/
theorem fifths_plane (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) (v : ℚ) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(669.271 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 5) ^ 2) + (v : ℝ) * Real.pi ^ 2) - (p : ℝ) / q| := by
  sorry

/-- `ψ'(a/5) - π²/6`. -/
theorem fifths_sub_zeta2 (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(15.607 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 5) ^ 2) - Real.pi ^ 2 / 6) - (p : ℝ) / q| := by
  sorry

/-- `ψ'(a/5) - π²/2`. -/
theorem fifths_sub_pi2_half (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(414.642 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 5) ^ 2) - Real.pi ^ 2 / 2) - (p : ℝ) / q| := by
  sorry

/-- `4 ψ'(a/5) - π²`. -/
theorem four_fifths_sub_pi2 (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(87.443 : ℝ)) <
        |(4 * (∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 5) ^ 2) - Real.pi ^ 2) - (p : ℝ) / q| := by
  sorry

/-- `3 ψ'(a/5) - 7π²/6`. -/
theorem three_fifths_sub_pi2 (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(89.342 : ℝ)) <
        |(3 * (∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 5) ^ 2) - 7 * Real.pi ^ 2 / 6) - (p : ℝ) / q| := by
  sorry

/-- `L(2, χ₋₃) + v π²` for every rational `v`: the plane of `L(2, χ₋₃)` and `π²`. -/
theorem chi3_plane (v : ℚ) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(16.720 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2)) + (v : ℝ) * Real.pi ^ 2) - (p : ℝ) / q| := by
  sorry

/-- `L(2, χ₋₃)`. -/
theorem chi3 :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(12.839 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2))) - (p : ℝ) / q| := by
  sorry

/-- `L(2, χ₋₃) ± π²/9`. -/
theorem chi3_pi2_over_9 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(8.649 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2)) + (ε : ℝ) * Real.pi ^ 2 / 9) - (p : ℝ) / q| := by
  sorry

/-- `L(2, χ₋₃) ± 2π²/27`. -/
theorem chi3_two_pi2_over_27 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(12.047 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2)) + (ε : ℝ) * (2 * Real.pi ^ 2) / 27) - (p : ℝ) / q| := by
  sorry

/-- `L(2, χ₋₃) ± π²/27`. -/
theorem chi3_pi2_over_27 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(12.831 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2)) + (ε : ℝ) * Real.pi ^ 2 / 27) - (p : ℝ) / q| := by
  sorry

/-- `L(2, χ₋₃) ± π²/18`. -/
theorem chi3_pi2_over_18 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(15.507 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2)) + (ε : ℝ) * Real.pi ^ 2 / 18) - (p : ℝ) / q| := by
  sorry

/-- `ψ'(1/6)`. -/
theorem sixth_one :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(16.614 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + 1 / 6) ^ 2)) - (p : ℝ) / q| := by
  sorry

/-- `ψ'(5/6)`. -/
theorem sixth_five :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(16.614 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + 5 / 6) ^ 2)) - (p : ℝ) / q| := by
  sorry

/-- `24 G ± 13π²/6`. -/
theorem catalan_13_pi2 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(247.841 : ℝ)) <
        |(24 * (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) + (ε : ℝ) * (13 * Real.pi ^ 2) / 6) - (p : ℝ) / q| := by
  sorry

/-- `G ± 5π²/48`. -/
theorem catalan_5_pi2 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(18.856 : ℝ)) <
        |((∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) + (ε : ℝ) * (5 * Real.pi ^ 2) / 48) - (p : ℝ) / q| := by
  sorry

/-- `ψ'(a/7) - π²/6`. -/
theorem sevenths_sub_zeta2 (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 6) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(43.937 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 7) ^ 2) - Real.pi ^ 2 / 6) - (p : ℝ) / q| := by
  sorry

/-- `π²/6`, so also `π²`. -/
theorem zeta_two :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(5.895 : ℝ)) <
        |(Real.pi ^ 2 / 6) - (p : ℝ) / q| := by
  sorry

/-- `ζ(3)`. -/
theorem zeta_three :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(5.654 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3)) - (p : ℝ) / q| := by
  sorry

/-- The plane of `ζ(3)` and `π²`. -/
theorem zeta_three_pi2_plane (u v : ℚ) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(149.965 : ℝ)) <
        |((u : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) + (v : ℝ) * Real.pi ^ 2) - (p : ℝ) / q| := by
  sorry

/-- The plane of `ζ(3)` and `π⁴`. -/
theorem zeta_three_pi4_plane (u v : ℚ) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(53.661 : ℝ)) <
        |((u : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) + (v : ℝ) * Real.pi ^ 4) - (p : ℝ) / q| := by
  sorry

end MovingLowner
