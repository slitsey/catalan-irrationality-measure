module

public import CatalanCore.GNV.Witness.SeedMinusBridge

/-!
# Matrix readers for the sigma = +1 G239 seed certificate

The packed dot-product calculus (`Vec`, `dotCheck`, `dotSound`, `RowCheck`) is the generic one of
`SeedMinusBridge`; this file only adds the list-indexed matrix readers `lm`, `cm` and the
product theorem for a list of checked rows.  No data appears here.
-/

@[expose] public section

open scoped BigOperators
open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedPlus

/-- The matrix whose `i`-th row is the `i`-th list. -/
def lm {m n : Nat} (xs : List (List Nat)) : Matrix (Fin m) (Fin n) (ZMod 1429) :=
  fun i k => (((xs.getD i.val []).getD k.val 0 : Nat) : ZMod 1429)

/-- The matrix whose `j`-th column is the `j`-th list. -/
def cm {n k : Nat} (xs : List (List Nat)) : Matrix (Fin n) (Fin k) (ZMod 1429) :=
  fun i j => (((xs.getD j.val []).getD i.val 0 : Nat) : ZMod 1429)

theorem getD_map_of_lt {α β : Type} (l : List α) (f : α → β) (b : β) (i : Nat)
    (hi : i < l.length) : (l.map f).getD i b = f l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The product of checked rows with a column table is the matrix of the recorded outputs. -/
theorem product_eq {n m k : Nat} (h0 : 0 < n) (hn : n ≤ 232) (d : Nat) (hd : d = radix ^ (n - 1))
    (cols : List (Vec n true)) (hk : cols.length = k) (rows : List (RowCheck n cols d))
    (hm : rows.length = m) :
    (lm ((rows.map RowCheck.vec).map Vec.raw) : Matrix (Fin m) (Fin n) (ZMod 1429)) *
        (cm (cols.map Vec.raw) : Matrix (Fin n) (Fin k) (ZMod 1429)) =
      (lm (rows.map RowCheck.out) : Matrix (Fin m) (Fin k) (ZMod 1429)) := by
  ext i j
  have hi : i.val < rows.length := by rw [hm]; exact i.isLt
  have hj : j.val < cols.length := by rw [hk]; exact j.isLt
  rw [Matrix.mul_apply]
  have e1 : ((rows.map RowCheck.vec).map Vec.raw).getD i.val [] = (rows[i.val]).vec.raw := by
    rw [List.map_map, getD_map_of_lt _ _ _ _ hi]; rfl
  have e2 : (cols.map Vec.raw).getD j.val [] = (cols[j.val]).raw :=
    getD_map_of_lt _ _ _ _ hj
  have e3 : (rows[i.val]).out.getD j.val 0 = dotCheck d (rows[i.val]).vec cols[j.val] := by
    have h := (rows[i.val]).ok
    have := congrArg (fun l : List Nat => l.getD j.val 0) h
    rw [getD_map_of_lt _ _ _ _ hj] at this
    exact this.symm
  have e4 : (rows.map RowCheck.out).getD i.val [] = (rows[i.val]).out := by
    rw [getD_map_of_lt _ _ _ _ hi]
  simp only [lm, cm, e1, e2, e4]
  rw [e3, dotSound h0 hn d hd]

end CatalanCore.GNV.Witness.SeedPlus
