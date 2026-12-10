module

public import CatalanCore.GNV.Witness.RowsChkP0
public import CatalanCore.GNV.Witness.RowsChkP1
public import CatalanCore.GNV.Witness.RowsChkP2
public import CatalanCore.GNV.Witness.RowsChkP3
public import CatalanCore.GNV.Witness.RowsChkP4
public import CatalanCore.GNV.Witness.RowsChkP5
public import CatalanCore.GNV.Witness.RowsChkP6
public import CatalanCore.GNV.Witness.RowsChkP7
public import CatalanCore.GNV.Witness.RowsChkP8
public import CatalanCore.GNV.Witness.RowsChkP9
public import CatalanCore.GNV.Witness.RowsChkP10
public import CatalanCore.GNV.Witness.RowsChkP11
public import CatalanCore.GNV.Witness.RowsChkP12
public import CatalanCore.GNV.Witness.RowsChkP13
public import CatalanCore.GNV.Witness.RowsChkP14
public import CatalanCore.GNV.Witness.RowsChkP15
public import CatalanCore.GNV.Witness.RowsChkP16
public import CatalanCore.GNV.Witness.RowsChkP17
public import CatalanCore.GNV.Witness.RowsChkP18
public import CatalanCore.GNV.Witness.RowsChkP19
public import CatalanCore.GNV.Witness.RowsDataQ
public import CatalanCore.GNV.Witness.RowsDataFM

/-!
# Stage A: P * F_M (assembled)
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

theorem PFMlist_rel : ∀ r, r < 233 → PFMlist.getD r 0 = prodW 232 (decode wR 315 (Prow r)) FMlist := by
  intro r hr
  by_cases hc0 : r < 6
  · have h := PFMlist_rel_0 (r - 0) (by omega)
    rwa [show 0 + (r - 0) = r by omega] at h
  by_cases hc1 : r < 12
  · have h := PFMlist_rel_1 (r - 6) (by omega)
    rwa [show 6 + (r - 6) = r by omega] at h
  by_cases hc2 : r < 18
  · have h := PFMlist_rel_2 (r - 12) (by omega)
    rwa [show 12 + (r - 12) = r by omega] at h
  by_cases hc3 : r < 24
  · have h := PFMlist_rel_3 (r - 18) (by omega)
    rwa [show 18 + (r - 18) = r by omega] at h
  by_cases hc4 : r < 30
  · have h := PFMlist_rel_4 (r - 24) (by omega)
    rwa [show 24 + (r - 24) = r by omega] at h
  by_cases hc5 : r < 36
  · have h := PFMlist_rel_5 (r - 30) (by omega)
    rwa [show 30 + (r - 30) = r by omega] at h
  by_cases hc6 : r < 42
  · have h := PFMlist_rel_6 (r - 36) (by omega)
    rwa [show 36 + (r - 36) = r by omega] at h
  by_cases hc7 : r < 48
  · have h := PFMlist_rel_7 (r - 42) (by omega)
    rwa [show 42 + (r - 42) = r by omega] at h
  by_cases hc8 : r < 54
  · have h := PFMlist_rel_8 (r - 48) (by omega)
    rwa [show 48 + (r - 48) = r by omega] at h
  by_cases hc9 : r < 60
  · have h := PFMlist_rel_9 (r - 54) (by omega)
    rwa [show 54 + (r - 54) = r by omega] at h
  by_cases hc10 : r < 66
  · have h := PFMlist_rel_10 (r - 60) (by omega)
    rwa [show 60 + (r - 60) = r by omega] at h
  by_cases hc11 : r < 72
  · have h := PFMlist_rel_11 (r - 66) (by omega)
    rwa [show 66 + (r - 66) = r by omega] at h
  by_cases hc12 : r < 78
  · have h := PFMlist_rel_12 (r - 72) (by omega)
    rwa [show 72 + (r - 72) = r by omega] at h
  by_cases hc13 : r < 84
  · have h := PFMlist_rel_13 (r - 78) (by omega)
    rwa [show 78 + (r - 78) = r by omega] at h
  by_cases hc14 : r < 90
  · have h := PFMlist_rel_14 (r - 84) (by omega)
    rwa [show 84 + (r - 84) = r by omega] at h
  by_cases hc15 : r < 96
  · have h := PFMlist_rel_15 (r - 90) (by omega)
    rwa [show 90 + (r - 90) = r by omega] at h
  by_cases hc16 : r < 102
  · have h := PFMlist_rel_16 (r - 96) (by omega)
    rwa [show 96 + (r - 96) = r by omega] at h
  by_cases hc17 : r < 108
  · have h := PFMlist_rel_17 (r - 102) (by omega)
    rwa [show 102 + (r - 102) = r by omega] at h
  by_cases hc18 : r < 114
  · have h := PFMlist_rel_18 (r - 108) (by omega)
    rwa [show 108 + (r - 108) = r by omega] at h
  by_cases hc19 : r < 120
  · have h := PFMlist_rel_19 (r - 114) (by omega)
    rwa [show 114 + (r - 114) = r by omega] at h
  by_cases hc20 : r < 126
  · have h := PFMlist_rel_20 (r - 120) (by omega)
    rwa [show 120 + (r - 120) = r by omega] at h
  by_cases hc21 : r < 132
  · have h := PFMlist_rel_21 (r - 126) (by omega)
    rwa [show 126 + (r - 126) = r by omega] at h
  by_cases hc22 : r < 138
  · have h := PFMlist_rel_22 (r - 132) (by omega)
    rwa [show 132 + (r - 132) = r by omega] at h
  by_cases hc23 : r < 144
  · have h := PFMlist_rel_23 (r - 138) (by omega)
    rwa [show 138 + (r - 138) = r by omega] at h
  by_cases hc24 : r < 150
  · have h := PFMlist_rel_24 (r - 144) (by omega)
    rwa [show 144 + (r - 144) = r by omega] at h
  by_cases hc25 : r < 156
  · have h := PFMlist_rel_25 (r - 150) (by omega)
    rwa [show 150 + (r - 150) = r by omega] at h
  by_cases hc26 : r < 162
  · have h := PFMlist_rel_26 (r - 156) (by omega)
    rwa [show 156 + (r - 156) = r by omega] at h
  by_cases hc27 : r < 168
  · have h := PFMlist_rel_27 (r - 162) (by omega)
    rwa [show 162 + (r - 162) = r by omega] at h
  by_cases hc28 : r < 174
  · have h := PFMlist_rel_28 (r - 168) (by omega)
    rwa [show 168 + (r - 168) = r by omega] at h
  by_cases hc29 : r < 180
  · have h := PFMlist_rel_29 (r - 174) (by omega)
    rwa [show 174 + (r - 174) = r by omega] at h
  by_cases hc30 : r < 186
  · have h := PFMlist_rel_30 (r - 180) (by omega)
    rwa [show 180 + (r - 180) = r by omega] at h
  by_cases hc31 : r < 192
  · have h := PFMlist_rel_31 (r - 186) (by omega)
    rwa [show 186 + (r - 186) = r by omega] at h
  by_cases hc32 : r < 198
  · have h := PFMlist_rel_32 (r - 192) (by omega)
    rwa [show 192 + (r - 192) = r by omega] at h
  by_cases hc33 : r < 204
  · have h := PFMlist_rel_33 (r - 198) (by omega)
    rwa [show 198 + (r - 198) = r by omega] at h
  by_cases hc34 : r < 210
  · have h := PFMlist_rel_34 (r - 204) (by omega)
    rwa [show 204 + (r - 204) = r by omega] at h
  by_cases hc35 : r < 216
  · have h := PFMlist_rel_35 (r - 210) (by omega)
    rwa [show 210 + (r - 210) = r by omega] at h
  by_cases hc36 : r < 222
  · have h := PFMlist_rel_36 (r - 216) (by omega)
    rwa [show 216 + (r - 216) = r by omega] at h
  by_cases hc37 : r < 228
  · have h := PFMlist_rel_37 (r - 222) (by omega)
    rwa [show 222 + (r - 222) = r by omega] at h
  have h := PFMlist_rel_38 (r - 228) (by omega)
  rwa [show 228 + (r - 228) = r by omega] at h

theorem PFM_getD (r : ℕ) (hr : r < 233) : PFMlist.getD r 0 = prodW 232 (decode wR 315 (Prow r)) FMlist := PFMlist_rel r hr

theorem bnd_PFM (r : ℕ) (hr : r < 233) : Bnd wR 1428 (PFMlist.getD r 0) := by
  rw [PFM_getD r hr]; exact bnd_redw (by norm_num) p_le_wR _ _

theorem PFM_spec (r : ℕ) (hr : r < 233) (k : ℕ) (hk : k < 232) :
    (dig wR (PFMlist.getD r 0) k : ZMod 1429) =
      ∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) * (dig wR (FMlist.getD i 0) k : ZMod 1429) := by
  rw [PFM_getD r hr, prodW_dig (decode wR 315 (Prow r)) FMlist
    (by rw [decode_length, FMlist_length]) (by simp [decode_length])
    (decode_mem_le _ _ (Prow_bnd r hr))
    FMlist_bnd 232 k hk, decode_length]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [decode_getD _ _ _ _ (Finset.mem_range.mp hi)]

end CatalanCore.GNV.Witness
