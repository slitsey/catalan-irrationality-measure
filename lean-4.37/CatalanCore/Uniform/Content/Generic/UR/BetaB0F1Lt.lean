module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0F1Ge

/-! # Beta B0, `f1` rows with `|X| < d`: pointwise (per-fibre) inequalities -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

section Pointwise

variable (d ρ a x : ℕ)

/-- `(d - |X| , z, r) = (1, 2, 1)`: dominated by `F_A`. -/
theorem betaB0F1_pt121 (hd : 4 ≤ d) (hρ : ρ + 1 = d) (hxa : ρ ≤ a + x) (hxr : x ≤ ρ) :
    ((d - a : ℕ) : ℤ) + (betaB0F1CapA d ρ 2 1 a x : ℤ) - ((d : ℤ) - a) ≤
      max (1 - ((d : ℤ) - a)) 0 + (if x = 0 ∧ a ≤ ρ then 1 else 0) := by
  unfold betaB0F1CapA betaB0F1s
  split_ifs <;> omega

/-- `(1, 3, 1)`: dominated by `F_A` with `w` for `v`. -/
theorem betaB0F1_pt131 (hd : 4 ≤ d) (hρ : ρ + 1 = d) (hxa : ρ ≤ a + x) (hxr : x ≤ ρ) :
    ((d - a : ℕ) : ℤ) + (betaB0F1CapA d ρ 3 1 a x : ℤ) - ((d : ℤ) - a) ≤
      max (1 - ((d : ℤ) - a)) 0 + (if x = 0 ∧ a ≤ ρ then 1 else 0) := by
  unfold betaB0F1CapA betaB0F1s
  split_ifs <;> omega

/-- `(1, 3, 2)`: dominated by `F_B`. -/
theorem betaB0F1_pt132 (hd : 4 ≤ d) (hρ : ρ + 1 = d) (hxa : ρ ≤ a + x) (hxr : x ≤ ρ) :
    ((d - a : ℕ) : ℤ) + (betaB0F1CapA d ρ 3 2 a x : ℤ) - ((d : ℤ) - a) ≤
      max (2 - ((d : ℤ) - a)) 0 +
        (if a + x = ρ ∧ 1 ≤ (d : ℤ) - a ∧ (d : ℤ) - a ≤ 2 then 1 else 0) := by
  unfold betaB0F1CapA betaB0F1s
  split_ifs <;> omega

/-- `(2, 3, 1)`: dominated by `F_C`. -/
theorem betaB0F1_pt231 (hd : 4 ≤ d) (hρ : ρ + 2 = d) (hxa : ρ ≤ a + x) (hxr : x ≤ ρ) :
    ((d - a : ℕ) : ℤ) + (betaB0F1CapA d ρ 3 1 a x : ℤ) - ((d : ℤ) - a) ≤
      max (1 - ((d : ℤ) - a)) 0 +
        (if x = 0 ∧ 1 ≤ (d : ℤ) - a ∧ (d : ℤ) - a ≤ 2 then 1 else 0) := by
  unfold betaB0F1CapA betaB0F1s
  split_ifs <;> omega

/-- `r = 0`: the value is the full row. -/
theorem betaB0F1_pt0 (z : ℕ) (hd : 4 ≤ d) (hz : z ≤ 4) (hxa : ρ ≤ a + x) :
    ((d - a : ℕ) : ℤ) + (betaB0F1CapA d ρ z 0 a x : ℤ) - ((d : ℤ) - a) ≤ max (0 - ((d : ℤ) - a)) 0 := by
  unfold betaB0F1CapA betaB0F1s
  omega

/-- Adding the minus label costs one: capA at `(z+1, r)` against `(z, r-1)`. -/
theorem betaB0F1_ptMinus (z r : ℕ) (hd : 4 ≤ d) (hz : z + 1 ≤ 4) (hρ : ρ < d) (hr : 1 ≤ r)
    (hrs : r ≤ betaB0F1s d ρ (z + 1)) (hxa : ρ ≤ a + x) (hxr : x ≤ ρ) :
    (betaB0F1CapA d ρ (z + 1) r a x : ℤ) ≤ (betaB0F1CapA d ρ z (r - 1) a x : ℤ) + 1 := by
  unfold betaB0F1CapA betaB0F1s at *
  omega

end Pointwise

end

end CatalanCore.Uniform.Content.Generic.UR
