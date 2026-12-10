module

public import CatalanCore.GNV.Witness.RowsChkFZ0
public import CatalanCore.GNV.Witness.RowsChkFZ1
public import CatalanCore.GNV.Witness.RowsChkFZ2
public import CatalanCore.GNV.Witness.RowsChkFZ3
public import CatalanCore.GNV.Witness.RowsChkFZ4
public import CatalanCore.GNV.Witness.RowsChkFZ5
public import CatalanCore.GNV.Witness.RowsChkFZ6
public import CatalanCore.GNV.Witness.RowsChkFZ7
public import CatalanCore.GNV.Witness.RowsDataZ

/-!
# Stage A: FZlist (assembled)
-/

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option profiler true
set_option profiler.threshold 500

open Polynomial CatalanMeasure.Parametric

namespace CatalanCore.GNV.Witness

theorem FZlist_rel : ∀ i, i < 315 → FZlist.getD i 0 = filtW (Zlist.getD i 0) := by
  intro i hi
  by_cases hc0 : i < 20
  · have h := FZlist_rel_0 (i - 0) (by omega)
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases hc1 : i < 40
  · have h := FZlist_rel_1 (i - 20) (by omega)
    rwa [show 20 + (i - 20) = i by omega] at h
  by_cases hc2 : i < 60
  · have h := FZlist_rel_2 (i - 40) (by omega)
    rwa [show 40 + (i - 40) = i by omega] at h
  by_cases hc3 : i < 80
  · have h := FZlist_rel_3 (i - 60) (by omega)
    rwa [show 60 + (i - 60) = i by omega] at h
  by_cases hc4 : i < 100
  · have h := FZlist_rel_4 (i - 80) (by omega)
    rwa [show 80 + (i - 80) = i by omega] at h
  by_cases hc5 : i < 120
  · have h := FZlist_rel_5 (i - 100) (by omega)
    rwa [show 100 + (i - 100) = i by omega] at h
  by_cases hc6 : i < 140
  · have h := FZlist_rel_6 (i - 120) (by omega)
    rwa [show 120 + (i - 120) = i by omega] at h
  by_cases hc7 : i < 160
  · have h := FZlist_rel_7 (i - 140) (by omega)
    rwa [show 140 + (i - 140) = i by omega] at h
  by_cases hc8 : i < 180
  · have h := FZlist_rel_8 (i - 160) (by omega)
    rwa [show 160 + (i - 160) = i by omega] at h
  by_cases hc9 : i < 200
  · have h := FZlist_rel_9 (i - 180) (by omega)
    rwa [show 180 + (i - 180) = i by omega] at h
  by_cases hc10 : i < 220
  · have h := FZlist_rel_10 (i - 200) (by omega)
    rwa [show 200 + (i - 200) = i by omega] at h
  by_cases hc11 : i < 240
  · have h := FZlist_rel_11 (i - 220) (by omega)
    rwa [show 220 + (i - 220) = i by omega] at h
  by_cases hc12 : i < 260
  · have h := FZlist_rel_12 (i - 240) (by omega)
    rwa [show 240 + (i - 240) = i by omega] at h
  by_cases hc13 : i < 280
  · have h := FZlist_rel_13 (i - 260) (by omega)
    rwa [show 260 + (i - 260) = i by omega] at h
  by_cases hc14 : i < 300
  · have h := FZlist_rel_14 (i - 280) (by omega)
    rwa [show 280 + (i - 280) = i by omega] at h
  have h := FZlist_rel_15 (i - 300) (by omega)
  rwa [show 300 + (i - 300) = i by omega] at h

theorem FZlist_getD (i : ℕ) (hi : i < 315) : FZlist.getD i 0 = filtW (Zlist.getD i 0) := FZlist_rel i hi

theorem FZlist_bnd : ∀ w ∈ FZlist, Bnd wR 1428 w := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  have hi' : i < 315 := by rw [FZlist_length] at hi; exact hi
  rw [← List.getD_eq_getElem _ 0 hi, FZlist_getD i hi']
  exact bnd_filtW _

theorem FZ_spec (i : ℕ) (hi : i < 315) (k : ℕ) (hk : k < 232) :
    (dig wR (FZlist.getD i 0) k : ZMod 1429) =
      ∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) * Zt i (35 + k + v) := by
  rw [FZlist_getD i hi, filtW_dig (Zrow_bnd i hi) k hk]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Zrow_spec i hi _ (by have := Finset.mem_range.mp hv; omega)]

end CatalanCore.GNV.Witness
