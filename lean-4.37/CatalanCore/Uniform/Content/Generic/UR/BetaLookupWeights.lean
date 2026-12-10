module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupLeaf

/-! # Beta shared lookup: the type weight table, reference side

The atoms of the B0 family depend on the TYPE `(d, π, σ)` only (`betaB0Atom D a` has no design),
so one table of weight vectors serves every Beta root: for each of the 7 × 24 × 6 = 1008 types
the list `(betaB0Atoms d π σ).map (atomWeights π)`.

`betaWeightRef` is the reference read, `betaWeightTableRef` the reference table, and
`betaWeightGroupRef i g` the rows of dimension index `i` and the cut-order block `g` (8 cut orders
times 6 plus orders, 48 types).  The literal for each group is checked against its reference by
one `decide +kernel` (BetaLookupRows0 … 6), and the groups are joined by one table lemma
(BetaLookupTable), the `LownerArmCounted` / `ClassDRow19Reads*` pattern.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

/-- The weight vectors of the atoms of the type `(d, π, σ)`. -/
def betaWeightRef (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) : List (List ℤ) :=
  (betaB0Atoms d π σ).map (atomWeights π)

/-- The reference table: dimension, cut order, plus order. -/
def betaWeightTableRef : List (List (List (List (List ℤ)))) :=
  betaDims.map fun d => betaCutOrders.map fun π => betaPlusOrders.map fun σ => betaWeightRef d π σ

/-- The `g`th block of 8 cut orders. -/
def betaCutBlock (g : ℕ) : List (List (Fin 4)) := (betaCutOrders.drop (8 * g)).take 8

/-- The rows of dimension index `i` and cut-order block `g`. -/
def betaWeightGroupRef (i g : ℕ) : List (List (List (List ℤ))) :=
  (betaCutBlock g).map fun π => betaPlusOrders.map fun σ => betaWeightRef (betaDims.getD i 0) π σ

/-- The rows of dimension index `i`. -/
def betaWeightDimRef (i : ℕ) : List (List (List (List ℤ))) :=
  betaWeightGroupRef i 0 ++ betaWeightGroupRef i 1 ++ betaWeightGroupRef i 2

theorem betaCutOrders_blocks :
    betaCutOrders = betaCutBlock 0 ++ betaCutBlock 1 ++ betaCutBlock 2 := by decide

theorem betaWeightDimRef_eq (d : ℕ) (i : ℕ) (hd : betaDims.getD i 0 = d) :
    betaCutOrders.map (fun π => betaPlusOrders.map fun σ => betaWeightRef d π σ) =
      betaWeightDimRef i := by
  unfold betaWeightDimRef betaWeightGroupRef
  rw [← hd]
  conv_lhs => rw [betaCutOrders_blocks]
  simp only [List.map_append]

theorem betaWeightTableRef_eq :
    betaWeightTableRef = [betaWeightDimRef 0, betaWeightDimRef 1, betaWeightDimRef 2,
      betaWeightDimRef 3, betaWeightDimRef 4, betaWeightDimRef 5, betaWeightDimRef 6] := by
  unfold betaWeightTableRef betaDims
  simp only [List.map_cons, List.map_nil]
  rw [betaWeightDimRef_eq 2 0 rfl, betaWeightDimRef_eq 3 1 rfl, betaWeightDimRef_eq 4 2 rfl,
    betaWeightDimRef_eq 5 3 rfl, betaWeightDimRef_eq 6 4 rfl, betaWeightDimRef_eq 7 5 rfl,
    betaWeightDimRef_eq 8 6 rfl]

end

end CatalanCore.Uniform.Content.Generic.UR
