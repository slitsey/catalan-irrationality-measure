module

public import CatalanCore.GNV.Witness.SeedPlusBridge
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Small list lemmas for the sigma = +1 certificate (no data)

Triangular zero patterns, diagonal products, the fold of residues, list transposition and
`getD` of appended lists.  Each is checked once here and used by the final assembly.
-/

@[expose] public section

open scoped BigOperators

namespace CatalanCore.GNV.Witness.SeedPlus

/-- Every entry strictly right of the diagonal is zero in each of the first `n` rows. -/
def lowerOK (n : Nat) (xs : List (List Nat)) : Bool :=
  (List.range n).all fun r => (xs.getD r []).drop (r + 1) == List.replicate (n - r - 1) 0

theorem lower_zero {n : Nat} {xs : List (List Nat)} (h : lowerOK n xs = true) {r k : Nat}
    (hr : r < n) (hrk : r < k) : (xs.getD r []).getD k 0 = 0 := by
  unfold lowerOK at h
  rw [List.all_eq_true] at h
  have h1 := h r (List.mem_range.mpr hr)
  have h2 : (xs.getD r []).drop (r + 1) = List.replicate (n - r - 1) 0 := by simpa using h1
  have h3 := congrArg (fun l : List Nat => l[k - (r + 1)]?) h2
  simp only [List.getElem?_drop, List.getElem?_replicate] at h3
  have e : r + 1 + (k - (r + 1)) = k := by omega
  rw [e] at h3
  rw [List.getD_eq_getElem?_getD, h3]
  split <;> simp

theorem prod_fin_range {α : Type} [CommMonoid α] (n : Nat) (f : Nat → α) :
    ∏ i : Fin n, f i.val = ((List.range n).map f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp [List.range_succ, ih]

def mulResidue (a b : Nat) : Nat := a * b % 1429

theorem foldResidue_sound (xs : List Nat) (a : Nat) :
    ((xs.foldl mulResidue a : Nat) : ZMod 1429) =
      (a : ZMod 1429) * (xs.map fun x : Nat => (x : ZMod 1429)).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons head tail ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih, mulResidue, ZMod.natCast_mod, Nat.cast_mul, mul_assoc]

/-- Transposition of `n` equal-length columns, by fuel. -/
def transposeN : Nat → List (List Nat) → List (List Nat)
  | 0, _ => []
  | n + 1, cs => (cs.map (fun c => c.headD 0)) :: transposeN n (cs.map List.tail)

theorem transposeN_getD (n : Nat) : ∀ (cs : List (List Nat)) (i : Nat), i < n →
    (transposeN n cs).getD i [] = cs.map (fun c => c.getD i 0) := by
  induction n with
  | zero => intro cs i h; omega
  | succ n ih =>
    intro cs i h
    cases i with
    | zero =>
      simp only [transposeN, List.getD_cons_zero]
      apply List.map_congr_left
      intro c _
      cases c <;> simp
    | succ i =>
      simp only [transposeN, List.getD_cons_succ]
      rw [ih _ i (by omega), List.map_map]
      apply List.map_congr_left
      intro c _
      cases c <;> simp

theorem getD_append_left' {α : Type} (A B : List α) (d : α) {i : Nat} (hi : i < A.length) :
    (A ++ B).getD i d = A.getD i d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

theorem getD_append_right' {α : Type} (A B : List α) (d : α) (i : Nat) :
    (A ++ B).getD (A.length + i) d = B.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_append_dropone (l : List Nat) (x : Nat) {j : Nat} (hj : j + 1 < l.length) :
    (l.drop 1 ++ [x]).getD j 0 = l.getD (j + 1) 0 := by
  rw [getD_append_left' _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

theorem getD_append_dropone_last (l : List Nat) (x : Nat) {j : Nat} (hl : l.length = j + 1) :
    (l.drop 1 ++ [x]).getD j 0 = x := by
  have : (l.drop 1).length = j := by simp [hl]
  have h := getD_append_right' (l.drop 1) [x] 0 0
  rw [Nat.add_zero] at h
  rw [← this]
  exact h.trans (by simp)

end CatalanCore.GNV.Witness.SeedPlus
