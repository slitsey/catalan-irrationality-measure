module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupRows0
public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupRows1
public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupRows2
public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupRows3
public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupRows4
public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupRows5
public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupRows6

/-! # Beta shared lookup: the type weight table (joined)

`betaWeightTable` is the literal table (7 dimensions, 24 cut orders, 6 plus orders, atoms, 9
weights), assembled from the row-group literals of BetaLookupRows0 … 6, each checked against the
reference by one kernel `decide`.  `betaWeightTable_eq` joins them: the table is the reference
table.  `betaWeightAt i j k` is the read by position; `betaWeightAt_eq` says it is the reference
weight list of the type `(dims[i], cuts[j], pluses[k])` for every index in range.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanMeasure.Parametric

noncomputable section

/-- The type weight table, from the row-group literals. -/
def betaWeightTable : List (List (List (List (List ℤ)))) :=
  [betaRowsLit_0_0 ++ betaRowsLit_0_1 ++ betaRowsLit_0_2,
    betaRowsLit_1_0 ++ betaRowsLit_1_1 ++ betaRowsLit_1_2,
    betaRowsLit_2_0 ++ betaRowsLit_2_1 ++ betaRowsLit_2_2,
    betaRowsLit_3_0 ++ betaRowsLit_3_1 ++ betaRowsLit_3_2,
    betaRowsLit_4_0 ++ betaRowsLit_4_1 ++ betaRowsLit_4_2,
    betaRowsLit_5_0 ++ betaRowsLit_5_1 ++ betaRowsLit_5_2,
    betaRowsLit_6_0 ++ betaRowsLit_6_1 ++ betaRowsLit_6_2]

theorem betaWeightTable_eq : betaWeightTable = betaWeightTableRef := by
  rw [betaWeightTableRef_eq]
  unfold betaWeightTable betaWeightDimRef
  rw [betaRowsLit_0_0_eq, betaRowsLit_0_1_eq, betaRowsLit_0_2_eq, betaRowsLit_1_0_eq, betaRowsLit_1_1_eq, betaRowsLit_1_2_eq, betaRowsLit_2_0_eq, betaRowsLit_2_1_eq, betaRowsLit_2_2_eq, betaRowsLit_3_0_eq, betaRowsLit_3_1_eq, betaRowsLit_3_2_eq, betaRowsLit_4_0_eq, betaRowsLit_4_1_eq, betaRowsLit_4_2_eq, betaRowsLit_5_0_eq, betaRowsLit_5_1_eq, betaRowsLit_5_2_eq, betaRowsLit_6_0_eq, betaRowsLit_6_1_eq, betaRowsLit_6_2_eq]

/-- The weight vectors of the type at positions `(i, j, k)` in `betaDims × betaCutOrders ×
betaPlusOrders`. -/
def betaWeightAt (i j k : ℕ) : List (List ℤ) :=
  ((betaWeightTable.getD i []).getD j []).getD k []

theorem getD_map_lt {α β : Type} (L : List α) (f : α → β) (i : ℕ) (h : i < L.length) (d : β)
    (d0 : α) : (L.map f).getD i d = f (L.getD i d0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h]
  simp

theorem betaWeightAt_eq (i j k : ℕ) (hi : i < 7) (hj : j < 24) (hk : k < 6) :
    betaWeightAt i j k =
      betaWeightRef (betaDims.getD i 0) (betaCutOrders.getD j []) (betaPlusOrders.getD k []) := by
  have hl1 : i < betaDims.length := by simpa [betaDims] using hi
  have hl2 : j < betaCutOrders.length := by simpa [betaCutOrders] using hj
  have hl3 : k < betaPlusOrders.length := by simpa [betaPlusOrders] using hk
  unfold betaWeightAt
  rw [betaWeightTable_eq]
  unfold betaWeightTableRef
  rw [getD_map_lt betaDims _ i hl1 [] 0, getD_map_lt betaCutOrders _ j hl2 [] [],
    getD_map_lt betaPlusOrders _ k hl3 [] []]

end

end CatalanCore.Uniform.Content.Generic.UR
