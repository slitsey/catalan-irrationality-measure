module

public import CatalanCore.GNV.Witness.SeedMinusBridge
public import CatalanCore.GNV.Witness.Binding

/-!
# Generic glue for the seed minus certificate (no data)

Entry formulas for packed row/column matrices, the product of a matrix with a companion matrix,
and cast lemmas between natural-number residues and `ZMod 1429`.
-/

@[expose] public section
open scoped BigOperators
open Polynomial

namespace CatalanCore.GNV.Witness.SeedMinus

theorem rowMatrix_congr {n m : ℕ} {f g : Fin m → Vec n false}
    (h : ∀ i, (f i).raw = (g i).raw) : rowMatrix f = rowMatrix g := by
  ext i j
  unfold rowMatrix
  rw [h i]

theorem getD_map_raw {n : ℕ} {b : Bool} (l : List (Vec n b)) (i : ℕ) (h : i < l.length) :
    (l.map Vec.raw).getD i [] = (l[i]'h).raw := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

/-- Entries of a column matrix, read from the raw lists. -/
theorem colMatrix_apply' {n k : ℕ} (cols : List (Vec n true)) (hl : cols.length = k)
    (i : Fin n) (j : Fin k) :
    colMatrix cols hl i j = ((((cols.map Vec.raw).getD j.val []).getD i.val 0 : ℕ) : F) := by
  have hj : j.val < cols.length := by rw [hl]; exact j.isLt
  unfold colMatrix
  rw [getD_map_raw cols j.val hj]

/-- Entries of a row matrix given by a list, read from the raw lists. -/
theorem rowMatrix_apply' {n m : ℕ} (rows : List (Vec n false)) (hl : rows.length = m)
    (i : Fin m) (j : Fin n) :
    rowMatrix (fun i : Fin m => rows[i.val]'(by rw [hl]; exact i.isLt)) i j =
      ((((rows.map Vec.raw).getD i.val []).getD j.val 0 : ℕ) : F) := by
  have hi : i.val < rows.length := by rw [hl]; exact i.isLt
  unfold rowMatrix
  rw [getD_map_raw rows i.val hi]

theorem natCast_neg_of_mod {a b : ℕ} (h : (a + b) % 1429 = 0) : ((a : ℕ) : F) = -((b : ℕ) : F) := by
  have h1 : ((a + b : ℕ) : F) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h
  rw [Nat.cast_add] at h1
  exact eq_neg_of_add_eq_zero_left h1

theorem natCast_eq_of_mod {a b : ℕ} (h : a % 1429 = b % 1429) : ((a : ℕ) : F) = ((b : ℕ) : F) := by
  rw [← ZMod.natCast_mod a 1429, h, ZMod.natCast_mod]

/-- A matrix times a companion matrix. -/
theorem mul_companion {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (c : Fin (k + 1) → F)
    (i j : Fin (k + 1)) :
    (T * PencilW.companion c) i j =
      if h : j.val = k then ∑ l, T i l * (-c l) else T i ⟨j.val + 1, by omega⟩ := by
  rw [Matrix.mul_apply]
  by_cases h : j.val = k
  · rw [dif_pos h]
    apply Finset.sum_congr rfl
    intro l _
    simp [PencilW.companion, h]
  · rw [dif_neg h]
    have hj : j.val + 1 < k + 1 := by have := j.isLt; omega
    rw [Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin (k + 1))]
    · simp [PencilW.companion, h]
    · intro l _ hl
      have hl' : l.val ≠ j.val + 1 := fun e => hl (Fin.ext e)
      simp [PencilW.companion, h, hl']
    · intro hh; exact absurd (Finset.mem_univ _) hh

end CatalanCore.GNV.Witness.SeedMinus
