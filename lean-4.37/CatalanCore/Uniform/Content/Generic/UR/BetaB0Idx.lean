module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Atom

/-! # Beta B0: the retained family `betaB0Idx` (closed rules) and B0 ⊆ family

Paper: B0-CORRECTED-THEOREM §4.5 with the repairs of B0-REPAIR-TO-AUDIT §A–§E.  A function of the
type `(d, π, σ)` only (through the signature `D = ⟨d, active, σ⟩`): no value of the design enters.

* pure covectors: `d ≥ 4`: the rows `f2 ∅ (1,false)`, `(2,false)`, `(1,true)`, `(2,true)`, `(3,true)`
  (`R₁, R₂ₐ, R₂ᵦ, R₃, R₄`; `R₄` only for `d ≥ 5`); `d ≤ 3`: the combined representatives.
* `R₂ₐ`, `D_P` unless `0` is `σ`-last; `R₂ᵦ`, `D_L` unless `0` is `σ`-first.
* `F_A` (planes ε=1, pivot position 1), `F_B` (lines ε=1, position 0), `F_C` (planes ε=1, position 2),
  `D_P` (plane ε=0, position 1), `D_L` (line ε=1, position 1), the ε=0 lines (positions 1, 0) and the
  ε=0 plane (position 2), on exact fibres and on the maximal common free/active ranges.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL CatalanCore.Uniform.Content.Generic.Eval

noncomputable section

/-- The five active lists of a signature. -/
def betaB0Act (D : BetaB0Sig) : List (List BetaModelRow) :=
  [D.active 0, D.active 1, D.active 2, D.active 3, D.active 4]

/-- The five free lists of a signature. -/
def betaB0FreeL (D : BetaB0Sig) : List (List BetaModelRow) :=
  (betaB0Act D).map (betaB0Diff betaB0Rows)

/-- Rows common to the sets at positions `a..b`, in row order. -/
def betaB0Common (S : List (List BetaModelRow)) (a b : ℕ) : List BetaModelRow :=
  betaB0Rows.filter fun r => ((S.drop a).take (b + 1 - a)).all fun s => decide (r ∈ s)

def betaB0Pairs : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4),
    (3, 3), (3, 4), (4, 4)]

/-- `[a,b]` is an inclusion-maximal range on which at least `k` rows are common. -/
def betaB0MaxRange (S : List (List BetaModelRow)) (k : ℕ) (ab : ℕ × ℕ) : Bool :=
  decide (k ≤ (betaB0Common S ab.1 ab.2).length) &&
    (ab.1 == 0 || !decide (k ≤ (betaB0Common S (ab.1 - 1) ab.2).length)) &&
    (ab.2 == 4 || !decide (k ≤ (betaB0Common S ab.1 (ab.2 + 1)).length))

/-- The witnesses of the maximal ranges of size `k`: the first `k` common rows. -/
def betaB0Wit (S : List (List BetaModelRow)) (k : ℕ) : List (List BetaModelRow) :=
  (betaB0Pairs.filter (betaB0MaxRange S k)).map fun ab => (betaB0Common S ab.1 ab.2).take k

/-- The pure covector representatives. -/
def betaB0Pure (D : BetaB0Sig) : List BetaB0Idx :=
  let d := D.dimension
  let σ := D.plusOrder
  let useA := decide (σ.getLast? ≠ some 0)
  let useB := decide (σ.head? ≠ some 0)
  if 4 ≤ d then
    [.f2 [] 1 false] ++ (if useA then [.f2 [] 2 false] else []) ++
      (if useB then [.f2 [] 1 true] else []) ++ [.f2 [] 2 true] ++
      (if 5 ≤ d then [.f2 [] 3 true] else [])
  else
    [.plane true (betaB0Rows.take d) 0] ++
      (if useA && decide (d = 3) then [.line true (betaB0Rows.take (9 - d)) 2] else []) ++
      (if useB then [.plane false (betaB0Rows.take (d - 1)) 0] else [])

/-- `F_A` on the exact fibres `|A_i| = d-1`, and `D_P`, `D_L` on the fibres `|A_i| = d-2`. -/
def betaB0Fibre (D : BetaB0Sig) : List BetaB0Idx :=
  let d := D.dimension
  let σ := D.plusOrder
  let useA := decide (σ.getLast? ≠ some 0)
  let useB := decide (σ.head? ≠ some 0)
  (betaB0Act D).flatMap fun A =>
    (if A.length + 1 = d then [BetaB0Idx.plane true A 1] else []) ++
    (if A.length + 2 = d then
      (if useA then [BetaB0Idx.plane false A 1] else []) ++
      (if useB then [BetaB0Idx.line true (betaB0Diff betaB0Rows A) 1] else [])
    else [])

/-- The range families: `F_B`, `F_C`, the ε=0 lines and the ε=0 plane. -/
def betaB0Range (D : BetaB0Sig) : List BetaB0Idx :=
  let d := D.dimension
  let act := betaB0Act D
  let free := betaB0FreeL D
  (if 2 ≤ d ∧ d ≤ 7 then (betaB0Wit free (7 - d)).map fun w => BetaB0Idx.line true w 0 else []) ++
  ((betaB0Wit act (d - 2)).map fun w => BetaB0Idx.plane true w 2) ++
  (if d ≤ 8 then (betaB0Wit free (9 - d)).map fun w => BetaB0Idx.line false w 1 else []) ++
  (if d ≤ 8 then (betaB0Wit free (8 - d)).map fun w => BetaB0Idx.line false w 0 else []) ++
  (if 4 ≤ d then (betaB0Wit act (d - 3)).map fun w => BetaB0Idx.plane false w 2 else [])

/-- **B0**: the retained family of the type `D`. -/
def betaB0Idx (D : BetaB0Sig) : List BetaB0Idx :=
  .full :: (betaB0Pure D ++ betaB0Fibre D ++ betaB0Range D)

end

end CatalanCore.Uniform.Content.Generic.UR
