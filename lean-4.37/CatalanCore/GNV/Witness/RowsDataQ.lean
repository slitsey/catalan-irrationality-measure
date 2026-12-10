module

public import CatalanCore.GNV.Witness.RowsChkQ0
public import CatalanCore.GNV.Witness.RowsChkQ1
public import CatalanCore.GNV.Witness.RowsChkQ2
public import CatalanCore.GNV.Witness.RowsChkQ3
public import CatalanCore.GNV.Witness.RowsChkQ4
public import CatalanCore.GNV.Witness.RowsChkQ5
public import CatalanCore.GNV.Witness.RowsChkQ6
public import CatalanCore.GNV.Witness.RowsChkE0
public import CatalanCore.GNV.Witness.RowsChkE1
public import CatalanCore.GNV.Witness.RowsChkE2
public import CatalanCore.GNV.Witness.RowsChkE3
public import CatalanCore.GNV.Witness.RowsChkE4
public import CatalanCore.GNV.Witness.RowsChkE5
public import CatalanCore.GNV.Witness.RowsChkE6

/-!
# Stage A rows of `rowP`/`rowD`: assembled from the chunk checks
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

theorem QL_rel : ∀ d, d < 210 → QL.getD (d+2) 0 = chebStep wR 1429 315 (QL.getD d 0) (QL.getD (d+1) 0) := by
  intro d hd
  by_cases hc0 : d < 15
  · have h := QL_rel_0 (d - 0) (by omega)
    rwa [show 0 + (d - 0) = d by omega] at h
  by_cases hc1 : d < 30
  · have h := QL_rel_1 (d - 15) (by omega)
    rwa [show 15 + (d - 15) = d by omega] at h
  by_cases hc2 : d < 45
  · have h := QL_rel_2 (d - 30) (by omega)
    rwa [show 30 + (d - 30) = d by omega] at h
  by_cases hc3 : d < 60
  · have h := QL_rel_3 (d - 45) (by omega)
    rwa [show 45 + (d - 45) = d by omega] at h
  by_cases hc4 : d < 75
  · have h := QL_rel_4 (d - 60) (by omega)
    rwa [show 60 + (d - 60) = d by omega] at h
  by_cases hc5 : d < 90
  · have h := QL_rel_5 (d - 75) (by omega)
    rwa [show 75 + (d - 75) = d by omega] at h
  by_cases hc6 : d < 105
  · have h := QL_rel_6 (d - 90) (by omega)
    rwa [show 90 + (d - 90) = d by omega] at h
  by_cases hc7 : d < 120
  · have h := QL_rel_7 (d - 105) (by omega)
    rwa [show 105 + (d - 105) = d by omega] at h
  by_cases hc8 : d < 135
  · have h := QL_rel_8 (d - 120) (by omega)
    rwa [show 120 + (d - 120) = d by omega] at h
  by_cases hc9 : d < 150
  · have h := QL_rel_9 (d - 135) (by omega)
    rwa [show 135 + (d - 135) = d by omega] at h
  by_cases hc10 : d < 165
  · have h := QL_rel_10 (d - 150) (by omega)
    rwa [show 150 + (d - 150) = d by omega] at h
  by_cases hc11 : d < 180
  · have h := QL_rel_11 (d - 165) (by omega)
    rwa [show 165 + (d - 165) = d by omega] at h
  by_cases hc12 : d < 195
  · have h := QL_rel_12 (d - 180) (by omega)
    rwa [show 180 + (d - 180) = d by omega] at h
  have h := QL_rel_13 (d - 195) (by omega)
  rwa [show 195 + (d - 195) = d by omega] at h

theorem EL_rel : ∀ d, d < 209 → EL.getD (d+2) 0 = chebStep wR 1429 315 (EL.getD d 0) (EL.getD (d+1) 0) := by
  intro d hd
  by_cases hc0 : d < 15
  · have h := EL_rel_0 (d - 0) (by omega)
    rwa [show 0 + (d - 0) = d by omega] at h
  by_cases hc1 : d < 30
  · have h := EL_rel_1 (d - 15) (by omega)
    rwa [show 15 + (d - 15) = d by omega] at h
  by_cases hc2 : d < 45
  · have h := EL_rel_2 (d - 30) (by omega)
    rwa [show 30 + (d - 30) = d by omega] at h
  by_cases hc3 : d < 60
  · have h := EL_rel_3 (d - 45) (by omega)
    rwa [show 45 + (d - 45) = d by omega] at h
  by_cases hc4 : d < 75
  · have h := EL_rel_4 (d - 60) (by omega)
    rwa [show 60 + (d - 60) = d by omega] at h
  by_cases hc5 : d < 90
  · have h := EL_rel_5 (d - 75) (by omega)
    rwa [show 75 + (d - 75) = d by omega] at h
  by_cases hc6 : d < 105
  · have h := EL_rel_6 (d - 90) (by omega)
    rwa [show 90 + (d - 90) = d by omega] at h
  by_cases hc7 : d < 120
  · have h := EL_rel_7 (d - 105) (by omega)
    rwa [show 105 + (d - 105) = d by omega] at h
  by_cases hc8 : d < 135
  · have h := EL_rel_8 (d - 120) (by omega)
    rwa [show 120 + (d - 120) = d by omega] at h
  by_cases hc9 : d < 150
  · have h := EL_rel_9 (d - 135) (by omega)
    rwa [show 135 + (d - 135) = d by omega] at h
  by_cases hc10 : d < 165
  · have h := EL_rel_10 (d - 150) (by omega)
    rwa [show 150 + (d - 150) = d by omega] at h
  by_cases hc11 : d < 180
  · have h := EL_rel_11 (d - 165) (by omega)
    rwa [show 165 + (d - 165) = d by omega] at h
  by_cases hc12 : d < 195
  · have h := EL_rel_12 (d - 180) (by omega)
    rwa [show 180 + (d - 180) = d by omega] at h
  have h := EL_rel_13 (d - 195) (by omega)
  rwa [show 195 + (d - 195) = d by omega] at h

theorem QL_pair : ∀ d, d + 1 < 212 → QL.getD d 0 = chebAt wR 1429 315 Q0 Q1 d ∧
    QL.getD (d + 1) 0 = chebAt wR 1429 315 Q0 Q1 (d + 1) := by
  intro d
  induction d with
  | zero => intro _; exact ⟨QL_row0, QL_row1⟩
  | succ d ih =>
    intro hd
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h2, ?_⟩
    rw [QL_rel d (by omega), h1, h2]
    try rfl

theorem QL_getD (d : ℕ) (hd : d < 212) : QL.getD d 0 = chebAt wR 1429 315 Q0 Q1 d := by
  cases d with
  | zero => exact QL_row0
  | succ d => exact (QL_pair d hd).2

theorem EL_pair : ∀ d, d + 1 < 211 → EL.getD d 0 = chebAt wR 1429 315 Q0 E1 d ∧
    EL.getD (d + 1) 0 = chebAt wR 1429 315 Q0 E1 (d + 1) := by
  intro d
  induction d with
  | zero => intro _; exact ⟨EL_row0, EL_row1⟩
  | succ d ih =>
    intro hd
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h2, ?_⟩
    rw [EL_rel d (by omega), h1, h2]
    try rfl

theorem EL_getD (d : ℕ) (hd : d < 211) : EL.getD d 0 = chebAt wR 1429 315 Q0 E1 d := by
  cases d with
  | zero => exact EL_row0
  | succ d => exact (EL_pair d hd).2

theorem Prow_bnd (r : ℕ) (hr : r < 233) : Bnd wR 1428 (Prow r) := by
  unfold Prow
  rw [QL_getD (dist r) (by have := dist_le r hr; omega)]
  have := chebAt_bnd (n := 315) (Q0 := Q0) (Q1 := Q1) (by norm_num) p_le_wR
    (by unfold wR; norm_num) bnd_Q0 bnd_Q1 (dist r)
  exact this.1

theorem Prow_spec (r : ℕ) (hr : r < 233) (i : ℕ) (hi : i < 315) :
    (dig wR (Prow r) i : ZMod 1429) =
      (((CatalanMeasure.Parametric.rowP g239 1 r).coeff i : ℤ) : ZMod 1429) := by
  unfold Prow
  rw [QL_getD (dist r) (by have := dist_le r hr; omega), cheb_row_T (dist r) (dist_le r hr) i,
    rowP_eq]

theorem Drow_bnd (r : ℕ) : Bnd wR 1428 (Drow r) := bnd_redw (by norm_num) p_le_wR _ _

theorem Drow_spec (r : ℕ) (hr : r < 233) (i : ℕ) (hi : i < 315) :
    (dig wR (Drow r) i : ZMod 1429) =
      (((CatalanMeasure.Parametric.rowD g239 1 r).coeff i : ℤ) : ZMod 1429) := by
  have hd := dist_le r hr
  have hE : Bnd wR 1428 (EL.getD (dist r - 1) 0) := by
    rw [EL_getD (dist r - 1) (by omega)]
    exact (chebAt_bnd (n := 315) (Q0 := Q0) (Q1 := E1) (by norm_num) p_le_wR
      (by unfold wR; norm_num) bnd_Q0 bnd_E1 (dist r - 1)).1
  have hs : sgn r * 1428 < wR := by
    have := sgn_le r
    calc sgn r * 1428 ≤ 1428 * 1428 := Nat.mul_le_mul_right _ this
      _ < wR := by unfold wR; norm_num
  unfold Drow
  rw [dig_redw (by norm_num) p_le_wR, if_pos hi, dig_mul wR_pos hE hs, ZMod.natCast_mod,
    Nat.cast_mul, sgn_cast]
  by_cases h21 : r = 21
  · subst h21
    have : CatalanMeasure.Parametric.rowD g239 1 21 = 0 := by
      unfold CatalanMeasure.Parametric.rowD
      have : rowOffset g239 1 21 = 0 := rfl
      rw [this, Int.sign_zero, map_zero, zero_mul, zero_mul]
    have hz : Int.sign (((21 : ℕ) : ℤ) - 21) = 0 := by norm_num
    rw [this, coeff_zero, hz]
    simp only [Int.cast_zero, zero_mul]
  · rw [rowD_eq r h21, coeff_C_mul, EL_getD (dist r - 1) (by omega),
      cheb_row_U (dist r - 1) (by omega) i]
    push_cast
    try rfl

end CatalanCore.GNV.Witness
