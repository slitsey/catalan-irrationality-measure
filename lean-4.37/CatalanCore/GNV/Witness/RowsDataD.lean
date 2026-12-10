module

public import CatalanCore.GNV.Witness.RowsChkD0
public import CatalanCore.GNV.Witness.RowsChkD1
public import CatalanCore.GNV.Witness.RowsChkD2
public import CatalanCore.GNV.Witness.RowsChkD3
public import CatalanCore.GNV.Witness.RowsChkD4
public import CatalanCore.GNV.Witness.RowsChkD5
public import CatalanCore.GNV.Witness.RowsChkD6
public import CatalanCore.GNV.Witness.RowsChkD7
public import CatalanCore.GNV.Witness.RowsChkD8
public import CatalanCore.GNV.Witness.RowsChkD9
public import CatalanCore.GNV.Witness.RowsChkD10
public import CatalanCore.GNV.Witness.RowsChkD11
public import CatalanCore.GNV.Witness.RowsChkD12
public import CatalanCore.GNV.Witness.RowsChkD13
public import CatalanCore.GNV.Witness.RowsChkD14
public import CatalanCore.GNV.Witness.RowsChkD15
public import CatalanCore.GNV.Witness.RowsChkD16
public import CatalanCore.GNV.Witness.RowsChkD17
public import CatalanCore.GNV.Witness.RowsChkD18
public import CatalanCore.GNV.Witness.RowsChkD19
public import CatalanCore.GNV.Witness.RowsChkD20
public import CatalanCore.GNV.Witness.RowsChkD21
public import CatalanCore.GNV.Witness.RowsChkD22
public import CatalanCore.GNV.Witness.RowsChkD23
public import CatalanCore.GNV.Witness.RowsDataQ
public import CatalanCore.GNV.Witness.RowsDataFZ

/-!
# Stage A: D * F_Z (assembled)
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

theorem DFZlist_rel : ∀ r, r < 233 → DFZlist.getD r 0 = prodW 232 (decode wR 315 (Drow r)) FZlist := by
  intro r hr
  by_cases hc0 : r < 5
  · have h := DFZlist_rel_0 (r - 0) (by omega)
    rwa [show 0 + (r - 0) = r by omega] at h
  by_cases hc1 : r < 10
  · have h := DFZlist_rel_1 (r - 5) (by omega)
    rwa [show 5 + (r - 5) = r by omega] at h
  by_cases hc2 : r < 15
  · have h := DFZlist_rel_2 (r - 10) (by omega)
    rwa [show 10 + (r - 10) = r by omega] at h
  by_cases hc3 : r < 20
  · have h := DFZlist_rel_3 (r - 15) (by omega)
    rwa [show 15 + (r - 15) = r by omega] at h
  by_cases hc4 : r < 25
  · have h := DFZlist_rel_4 (r - 20) (by omega)
    rwa [show 20 + (r - 20) = r by omega] at h
  by_cases hc5 : r < 30
  · have h := DFZlist_rel_5 (r - 25) (by omega)
    rwa [show 25 + (r - 25) = r by omega] at h
  by_cases hc6 : r < 35
  · have h := DFZlist_rel_6 (r - 30) (by omega)
    rwa [show 30 + (r - 30) = r by omega] at h
  by_cases hc7 : r < 40
  · have h := DFZlist_rel_7 (r - 35) (by omega)
    rwa [show 35 + (r - 35) = r by omega] at h
  by_cases hc8 : r < 45
  · have h := DFZlist_rel_8 (r - 40) (by omega)
    rwa [show 40 + (r - 40) = r by omega] at h
  by_cases hc9 : r < 50
  · have h := DFZlist_rel_9 (r - 45) (by omega)
    rwa [show 45 + (r - 45) = r by omega] at h
  by_cases hc10 : r < 55
  · have h := DFZlist_rel_10 (r - 50) (by omega)
    rwa [show 50 + (r - 50) = r by omega] at h
  by_cases hc11 : r < 60
  · have h := DFZlist_rel_11 (r - 55) (by omega)
    rwa [show 55 + (r - 55) = r by omega] at h
  by_cases hc12 : r < 65
  · have h := DFZlist_rel_12 (r - 60) (by omega)
    rwa [show 60 + (r - 60) = r by omega] at h
  by_cases hc13 : r < 70
  · have h := DFZlist_rel_13 (r - 65) (by omega)
    rwa [show 65 + (r - 65) = r by omega] at h
  by_cases hc14 : r < 75
  · have h := DFZlist_rel_14 (r - 70) (by omega)
    rwa [show 70 + (r - 70) = r by omega] at h
  by_cases hc15 : r < 80
  · have h := DFZlist_rel_15 (r - 75) (by omega)
    rwa [show 75 + (r - 75) = r by omega] at h
  by_cases hc16 : r < 85
  · have h := DFZlist_rel_16 (r - 80) (by omega)
    rwa [show 80 + (r - 80) = r by omega] at h
  by_cases hc17 : r < 90
  · have h := DFZlist_rel_17 (r - 85) (by omega)
    rwa [show 85 + (r - 85) = r by omega] at h
  by_cases hc18 : r < 95
  · have h := DFZlist_rel_18 (r - 90) (by omega)
    rwa [show 90 + (r - 90) = r by omega] at h
  by_cases hc19 : r < 100
  · have h := DFZlist_rel_19 (r - 95) (by omega)
    rwa [show 95 + (r - 95) = r by omega] at h
  by_cases hc20 : r < 105
  · have h := DFZlist_rel_20 (r - 100) (by omega)
    rwa [show 100 + (r - 100) = r by omega] at h
  by_cases hc21 : r < 110
  · have h := DFZlist_rel_21 (r - 105) (by omega)
    rwa [show 105 + (r - 105) = r by omega] at h
  by_cases hc22 : r < 115
  · have h := DFZlist_rel_22 (r - 110) (by omega)
    rwa [show 110 + (r - 110) = r by omega] at h
  by_cases hc23 : r < 120
  · have h := DFZlist_rel_23 (r - 115) (by omega)
    rwa [show 115 + (r - 115) = r by omega] at h
  by_cases hc24 : r < 125
  · have h := DFZlist_rel_24 (r - 120) (by omega)
    rwa [show 120 + (r - 120) = r by omega] at h
  by_cases hc25 : r < 130
  · have h := DFZlist_rel_25 (r - 125) (by omega)
    rwa [show 125 + (r - 125) = r by omega] at h
  by_cases hc26 : r < 135
  · have h := DFZlist_rel_26 (r - 130) (by omega)
    rwa [show 130 + (r - 130) = r by omega] at h
  by_cases hc27 : r < 140
  · have h := DFZlist_rel_27 (r - 135) (by omega)
    rwa [show 135 + (r - 135) = r by omega] at h
  by_cases hc28 : r < 145
  · have h := DFZlist_rel_28 (r - 140) (by omega)
    rwa [show 140 + (r - 140) = r by omega] at h
  by_cases hc29 : r < 150
  · have h := DFZlist_rel_29 (r - 145) (by omega)
    rwa [show 145 + (r - 145) = r by omega] at h
  by_cases hc30 : r < 155
  · have h := DFZlist_rel_30 (r - 150) (by omega)
    rwa [show 150 + (r - 150) = r by omega] at h
  by_cases hc31 : r < 160
  · have h := DFZlist_rel_31 (r - 155) (by omega)
    rwa [show 155 + (r - 155) = r by omega] at h
  by_cases hc32 : r < 165
  · have h := DFZlist_rel_32 (r - 160) (by omega)
    rwa [show 160 + (r - 160) = r by omega] at h
  by_cases hc33 : r < 170
  · have h := DFZlist_rel_33 (r - 165) (by omega)
    rwa [show 165 + (r - 165) = r by omega] at h
  by_cases hc34 : r < 175
  · have h := DFZlist_rel_34 (r - 170) (by omega)
    rwa [show 170 + (r - 170) = r by omega] at h
  by_cases hc35 : r < 180
  · have h := DFZlist_rel_35 (r - 175) (by omega)
    rwa [show 175 + (r - 175) = r by omega] at h
  by_cases hc36 : r < 185
  · have h := DFZlist_rel_36 (r - 180) (by omega)
    rwa [show 180 + (r - 180) = r by omega] at h
  by_cases hc37 : r < 190
  · have h := DFZlist_rel_37 (r - 185) (by omega)
    rwa [show 185 + (r - 185) = r by omega] at h
  by_cases hc38 : r < 195
  · have h := DFZlist_rel_38 (r - 190) (by omega)
    rwa [show 190 + (r - 190) = r by omega] at h
  by_cases hc39 : r < 200
  · have h := DFZlist_rel_39 (r - 195) (by omega)
    rwa [show 195 + (r - 195) = r by omega] at h
  by_cases hc40 : r < 205
  · have h := DFZlist_rel_40 (r - 200) (by omega)
    rwa [show 200 + (r - 200) = r by omega] at h
  by_cases hc41 : r < 210
  · have h := DFZlist_rel_41 (r - 205) (by omega)
    rwa [show 205 + (r - 205) = r by omega] at h
  by_cases hc42 : r < 215
  · have h := DFZlist_rel_42 (r - 210) (by omega)
    rwa [show 210 + (r - 210) = r by omega] at h
  by_cases hc43 : r < 220
  · have h := DFZlist_rel_43 (r - 215) (by omega)
    rwa [show 215 + (r - 215) = r by omega] at h
  by_cases hc44 : r < 225
  · have h := DFZlist_rel_44 (r - 220) (by omega)
    rwa [show 220 + (r - 220) = r by omega] at h
  by_cases hc45 : r < 230
  · have h := DFZlist_rel_45 (r - 225) (by omega)
    rwa [show 225 + (r - 225) = r by omega] at h
  have h := DFZlist_rel_46 (r - 230) (by omega)
  rwa [show 230 + (r - 230) = r by omega] at h

theorem DFZ_getD (r : ℕ) (hr : r < 233) : DFZlist.getD r 0 = prodW 232 (decode wR 315 (Drow r)) FZlist := DFZlist_rel r hr

theorem bnd_DFZ (r : ℕ) (hr : r < 233) : Bnd wR 1428 (DFZlist.getD r 0) := by
  rw [DFZ_getD r hr]; exact bnd_redw (by norm_num) p_le_wR _ _

theorem DFZ_spec (r : ℕ) (hr : r < 233) (k : ℕ) (hk : k < 232) :
    (dig wR (DFZlist.getD r 0) k : ZMod 1429) =
      ∑ i ∈ Finset.range 315, (dig wR (Drow r) i : ZMod 1429) * (dig wR (FZlist.getD i 0) k : ZMod 1429) := by
  rw [DFZ_getD r hr, prodW_dig (decode wR 315 (Drow r)) FZlist
    (by rw [decode_length, FZlist_length]) (by simp [decode_length])
    (decode_mem_le _ _ (Drow_bnd r))
    FZlist_bnd 232 k hk, decode_length]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [decode_getD _ _ _ _ (Finset.mem_range.mp hi)]

end CatalanCore.GNV.Witness
