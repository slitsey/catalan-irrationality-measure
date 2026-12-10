module

public import CatalanCore.GNV.Witness.RowsChkM0
public import CatalanCore.GNV.Witness.RowsChkM1
public import CatalanCore.GNV.Witness.RowsChkM2
public import CatalanCore.GNV.Witness.RowsChkM3
public import CatalanCore.GNV.Witness.RowsChkM4
public import CatalanCore.GNV.Witness.RowsChkM5
public import CatalanCore.GNV.Witness.RowsChkM6
public import CatalanCore.GNV.Witness.RowsChkM7

/-!
# Stage A rows: Mlist (assembled)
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

theorem Mlist_rel : ∀ i, i < 314 → Mlist.getD (i+1) 0 = chainStep wR 1429 278 (bML.getD (i+1) 0) (msL.getD i 0) uW (Mlist.getD i 0) := by
  intro i hi
  by_cases hc0 : i < 20
  · have h := Mlist_rel_0 (i - 0) (by omega)
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases hc1 : i < 40
  · have h := Mlist_rel_1 (i - 20) (by omega)
    rwa [show 20 + (i - 20) = i by omega] at h
  by_cases hc2 : i < 60
  · have h := Mlist_rel_2 (i - 40) (by omega)
    rwa [show 40 + (i - 40) = i by omega] at h
  by_cases hc3 : i < 80
  · have h := Mlist_rel_3 (i - 60) (by omega)
    rwa [show 60 + (i - 60) = i by omega] at h
  by_cases hc4 : i < 100
  · have h := Mlist_rel_4 (i - 80) (by omega)
    rwa [show 80 + (i - 80) = i by omega] at h
  by_cases hc5 : i < 120
  · have h := Mlist_rel_5 (i - 100) (by omega)
    rwa [show 100 + (i - 100) = i by omega] at h
  by_cases hc6 : i < 140
  · have h := Mlist_rel_6 (i - 120) (by omega)
    rwa [show 120 + (i - 120) = i by omega] at h
  by_cases hc7 : i < 160
  · have h := Mlist_rel_7 (i - 140) (by omega)
    rwa [show 140 + (i - 140) = i by omega] at h
  by_cases hc8 : i < 180
  · have h := Mlist_rel_8 (i - 160) (by omega)
    rwa [show 160 + (i - 160) = i by omega] at h
  by_cases hc9 : i < 200
  · have h := Mlist_rel_9 (i - 180) (by omega)
    rwa [show 180 + (i - 180) = i by omega] at h
  by_cases hc10 : i < 220
  · have h := Mlist_rel_10 (i - 200) (by omega)
    rwa [show 200 + (i - 200) = i by omega] at h
  by_cases hc11 : i < 240
  · have h := Mlist_rel_11 (i - 220) (by omega)
    rwa [show 220 + (i - 220) = i by omega] at h
  by_cases hc12 : i < 260
  · have h := Mlist_rel_12 (i - 240) (by omega)
    rwa [show 240 + (i - 240) = i by omega] at h
  by_cases hc13 : i < 280
  · have h := Mlist_rel_13 (i - 260) (by omega)
    rwa [show 260 + (i - 260) = i by omega] at h
  by_cases hc14 : i < 300
  · have h := Mlist_rel_14 (i - 280) (by omega)
    rwa [show 280 + (i - 280) = i by omega] at h
  have h := Mlist_rel_15 (i - 300) (by omega)
  rwa [show 300 + (i - 300) = i by omega] at h

theorem Mlist_getD : ∀ i, i < 315 → Mlist.getD i 0 = chainAt wR 1429 278 uW bML msL W0M i := by
  intro i
  induction i with
  | zero => intro _; exact Mlist_row0
  | succ i ih =>
    intro hi
    rw [Mlist_rel i (by omega), ih (by omega)]
    try rfl

theorem Mrow_bnd (i : ℕ) (hi : i < 315) : Bnd wR 1428 (Mlist.getD i 0) := by
  rw [Mlist_getD i hi]
  exact chainAt_bnd (by norm_num) p_le_wR carry1 bnd_W0M bnd_uW
    (fun i => getD_lt_of_all _ _ chk_lt.2.2.2.1 (by norm_num) i)
    (fun i => (getD_lt_of_all _ _ chk_lt.2.2.1 (by norm_num) i).le) i

theorem Mrow_spec (i : ℕ) (hi : i < 315) (j : ℕ) (hj : j < 279) :
    (dig wR (Mlist.getD i 0) j : ZMod 1429) = Mt i j := by
  rw [Mlist_getD i hi]
  refine chainAt_tab (r0 := bPz) (c := bMz) (s := msz) (u := ivz) (by norm_num) p_le_wR carry1
    bnd_W0M bnd_uW (fun i => getD_lt_of_all _ _ chk_lt.2.2.2.1 (by norm_num) i)
    (fun i => (getD_lt_of_all _ _ chk_lt.2.2.1 (by norm_num) i).le) ?_ (fun i => rfl)
    (fun i => rfl) ?_ i j (by omega)
  · intro j _
    unfold W0M
    rw [dig_pack wR_pos bPL (fun x hx => lt_of_lt_of_le (chk_lt.2.2.2.2.1 x hx) p_le_wR)]
    rfl
  · intro j hj
    unfold uW
    rw [dig_pack wR_pos (invL.take 278)
      (fun x hx => lt_of_lt_of_le (chk_lt.1 x (List.mem_of_mem_take hx)) p_le_wR),
      take_getD _ _ _ hj]
    rfl

end CatalanCore.GNV.Witness
