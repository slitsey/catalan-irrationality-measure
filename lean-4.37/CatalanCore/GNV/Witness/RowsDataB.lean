module

public import CatalanCore.GNV.Witness.RowsChkB0
public import CatalanCore.GNV.Witness.RowsChkB1
public import CatalanCore.GNV.Witness.RowsChkB2
public import CatalanCore.GNV.Witness.RowsChkB3
public import CatalanCore.GNV.Witness.RowsChkB4
public import CatalanCore.GNV.Witness.RowsChkB5
public import CatalanCore.GNV.Witness.RowsChkB6
public import CatalanCore.GNV.Witness.RowsChkB7
public import CatalanCore.GNV.Witness.RowsDataP
public import CatalanCore.GNV.Witness.RowsDataD

/-!
# Stage A: the constant matrix B (assembled)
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

theorem Blist_rel : ∀ r, r < 233 → Blist.getD r 0 = redw wR 1429 232 (PFMlist.getD r 0 + (1429 - 716) * DFZlist.getD r 0) := by
  intro r hr
  by_cases hc0 : r < 15
  · have h := Blist_rel_0 (r - 0) (by omega)
    rwa [show 0 + (r - 0) = r by omega] at h
  by_cases hc1 : r < 30
  · have h := Blist_rel_1 (r - 15) (by omega)
    rwa [show 15 + (r - 15) = r by omega] at h
  by_cases hc2 : r < 45
  · have h := Blist_rel_2 (r - 30) (by omega)
    rwa [show 30 + (r - 30) = r by omega] at h
  by_cases hc3 : r < 60
  · have h := Blist_rel_3 (r - 45) (by omega)
    rwa [show 45 + (r - 45) = r by omega] at h
  by_cases hc4 : r < 75
  · have h := Blist_rel_4 (r - 60) (by omega)
    rwa [show 60 + (r - 60) = r by omega] at h
  by_cases hc5 : r < 90
  · have h := Blist_rel_5 (r - 75) (by omega)
    rwa [show 75 + (r - 75) = r by omega] at h
  by_cases hc6 : r < 105
  · have h := Blist_rel_6 (r - 90) (by omega)
    rwa [show 90 + (r - 90) = r by omega] at h
  by_cases hc7 : r < 120
  · have h := Blist_rel_7 (r - 105) (by omega)
    rwa [show 105 + (r - 105) = r by omega] at h
  by_cases hc8 : r < 135
  · have h := Blist_rel_8 (r - 120) (by omega)
    rwa [show 120 + (r - 120) = r by omega] at h
  by_cases hc9 : r < 150
  · have h := Blist_rel_9 (r - 135) (by omega)
    rwa [show 135 + (r - 135) = r by omega] at h
  by_cases hc10 : r < 165
  · have h := Blist_rel_10 (r - 150) (by omega)
    rwa [show 150 + (r - 150) = r by omega] at h
  by_cases hc11 : r < 180
  · have h := Blist_rel_11 (r - 165) (by omega)
    rwa [show 165 + (r - 165) = r by omega] at h
  by_cases hc12 : r < 195
  · have h := Blist_rel_12 (r - 180) (by omega)
    rwa [show 180 + (r - 180) = r by omega] at h
  by_cases hc13 : r < 210
  · have h := Blist_rel_13 (r - 195) (by omega)
    rwa [show 195 + (r - 195) = r by omega] at h
  by_cases hc14 : r < 225
  · have h := Blist_rel_14 (r - 210) (by omega)
    rwa [show 210 + (r - 210) = r by omega] at h
  have h := Blist_rel_15 (r - 225) (by omega)
  rwa [show 225 + (r - 225) = r by omega] at h

theorem Blist_getD (r : ℕ) (hr : r < 233) :
    Blist.getD r 0 = redw wR 1429 232 (PFMlist.getD r 0 + (1429 - 716) * DFZlist.getD r 0) :=
  Blist_rel r hr

theorem B_spec (r : ℕ) (hr : r < 233) (k : ℕ) (hk : k < 232) :
    (dig wR (Blist.getD r 0) k : ZMod 1429) =
      (dig wR (PFMlist.getD r 0) k : ZMod 1429) - 716 * (dig wR (DFZlist.getD r 0) k : ZMod 1429) := by
  have hm : (1429 - 716) * 1428 < wR := by unfold wR; norm_num
  have hsum : 1428 + (1429 - 716) * 1428 < wR := by unfold wR; norm_num
  rw [Blist_getD r hr, dig_redw (by norm_num) p_le_wR, if_pos hk, ZMod.natCast_mod,
    dig_add wR_pos (bnd_PFM r hr) ((bnd_DFZ r hr).mul wR_pos hm) hsum,
    dig_mul wR_pos (bnd_DFZ r hr) hm]
  push_cast
  have h0' : (1429 : ZMod 1429) = 0 := by decide
  linear_combination (dig wR (DFZlist.getD r 0) k : ZMod 1429) * h0'

end CatalanCore.GNV.Witness
