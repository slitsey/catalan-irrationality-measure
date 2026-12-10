module

public import CatalanCore.Uniform.Content.Generic.HOL.BetaScheme

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- The six row conditions in the half-coset model. -/
inductive BetaModelRow
  | a
  | l₁
  | l₂
  | b
  | h₁
  | h₂
  deriving DecidableEq

/-- Breakpoint order b, A, L, H, with this order used at ties. -/
def betaThreshold (S : BetaScheme) (j : Fin 4) : ℚ :=
  ![S.b, S.A, S.L, S.Hdeg] j

def betaCut (S : BetaScheme) (y : ℚ) (j : Fin 4) : ℚ :=
  Int.fract (betaThreshold S j * y)

/-- The active rows at the normalized residue s=t/x. The upper
endpoints use the right side of their half-open cut. -/
def betaActiveAt (S : BetaScheme) (y s : ℚ) : Finset BetaModelRow :=
  (if s < betaCut S y 1 then {.a} else ∅) ∪
    (if s < betaCut S y 2 then {.l₁, .l₂} else ∅) ∪
    (if betaCut S y 0 ≤ s then {.b} else ∅) ∪
    (if betaCut S y 3 ≤ s then {.h₁, .h₂} else ∅)

/-- Bounds at κ, φ, γ and the minus covector, measured in units of
the prime. -/
def betaCovectorBounds (S : BetaScheme) (y : ℚ) : Fin 4 → ℚ :=
  ![Int.fract (S.q * y), 1 - Int.fract (S.h * y + 1 / 2),
    1 - Int.fract (S.h * y), 1 / 2]

/-- The integer dimension at the start of the GC five-type walk. -/
def betaChiZero (S : BetaScheme) (y : ℚ) : ℤ :=
  2 - 2 * ⌊S.L * y⌋ + 2 * ⌊S.Hdeg * y⌋ - ⌊S.A * y⌋ +
    ⌊S.b * y⌋ + ⌊S.q * y⌋ - ⌊S.h * y⌋ - ⌊S.h * y + 1 / 2⌋

/-- The cancellation of the scale terms in (C2), so the five-type
dimension reads only the fractions and the load bounds. -/
theorem betaChiZero_fractional (S : BetaScheme) (y : ℚ) :
    (betaChiZero S y : ℚ) =
      7 / 2 + 2 * betaCut S y 2 - 2 * betaCut S y 3 + betaCut S y 1 -
        betaCut S y 0 - betaCovectorBounds S y 0 - betaCovectorBounds S y 1 -
        betaCovectorBounds S y 2 := by
  have hlinear : 2 * S.L - 2 * S.Hdeg + S.A - S.b - S.q + 2 * S.h = 0 := by
    simp only [BetaScheme.Hdeg, BetaScheme.C, BetaScheme.L, BetaScheme.A]
    ring
  change (betaChiZero S y : ℚ) =
    7 / 2 + 2 * Int.fract (S.L * y) - 2 * Int.fract (S.Hdeg * y) + Int.fract (S.A * y) -
      Int.fract (S.b * y) - Int.fract (S.q * y) -
      (1 - Int.fract (S.h * y + 1 / 2)) - (1 - Int.fract (S.h * y))
  simp only [betaChiZero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.fract]
  linear_combination -y * hlinear

/-- The typed datum of one GC residue block. -/
structure BetaFibreDatum where
  left : ℚ
  right : ℚ
  active : Finset BetaModelRow
  expectedDim : ℤ

def BetaFibreDatum.length (C : BetaFibreDatum) : ℚ := C.right - C.left

/-- The four cut labels in increasing position and fixed label order. -/
def betaCutOrder (S : BetaScheme) (y : ℚ) : List (Fin 4) :=
  ([0, 1, 2, 3] : List (Fin 4)).mergeSort fun i j =>
    decide (betaCut S y i < betaCut S y j ∨ (betaCut S y i = betaCut S y j ∧ i ≤ j))

def betaActiveAfter (cuts : List (Fin 4)) (i : Fin 5) : Finset BetaModelRow :=
  let past := cuts.take i.val
  (if 1 ∈ past then ∅ else {.a}) ∪
    (if 2 ∈ past then ∅ else {.l₁, .l₂}) ∪
    (if 0 ∈ past then {.b} else ∅) ∪
    (if 3 ∈ past then {.h₁, .h₂} else ∅)

/-- Between the two fixed endpoints the four cuts supply the five
types, including empty intervals when cuts coincide. -/
def betaFibreData (S : BetaScheme) (y : ℚ) : Fin 5 → BetaFibreDatum :=
  let cuts := betaCutOrder S y
  let endpoints := [0] ++ cuts.map (betaCut S y) ++ [1]
  fun i =>
    let lo := endpoints[i.val]?.getD 0
    let hi := endpoints[i.val+1]?.getD 1
    let A := betaActiveAfter cuts i
    ⟨lo, hi, A, betaChiZero S y + 3 - (A.card : ℤ)⟩

end CatalanCore.Uniform.Content.Generic.UR
