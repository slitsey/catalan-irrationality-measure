module

public import CatalanCore.GNV.Witness.RowsAssemble
public import CatalanCore.GNV.GSeeds

/-!
# Stage A for the displacement rows (shared by the three G239 seeds)

`Llist`: the rows `r = 0, …, 232` of the `N = 1` displacement matrix `filteredCatalanCoeffRat g239 1`
mod `1429`, one packed word (radix `wR`, 232 digits) per row, by the same word calculus as the
`B` rows: `Krow i` is the 279-digit word of `j ↦ 4 · centralCoeffKernel (i - j)`, `FKlist` its
13-tap filtered rows, and row `r` of `Llist` is the combination of `FKlist` with the coefficients
of `rowP g239 1 r`.
-/

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Polynomial CatalanMeasure.Parametric
open CatalanCore.Krisman.PrimeDilation.Carry

namespace CatalanCore.GNV.Witness

/-- `4 · c_{d/2}` mod `1429` for even `d`, else `0`. -/
def a4 (d : ℕ) : ℕ := if d % 2 = 0 then 4 * ccL.getD (d / 2) 0 % 1429 else 0

/-- Entry `(i, j)` of `4 · centralCoeffKernel (i - j)` mod `1429`. -/
def Ka (i j : ℕ) : ℕ := if j ≤ i then a4 (i - j) else 0

def Krow (i : ℕ) : ℕ := pack wR ((List.range 279).map (Ka i))

def FKlist : List ℕ := (List.range 315).map fun i => filtW (Krow i)

def Llist : List ℕ := (List.range 233).map fun r => prodW 232 (decode wR 315 (Prow r)) FKlist

theorem a4_lt (d : ℕ) : a4 d < 1429 := by
  unfold a4
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · norm_num

theorem Ka_lt (i j : ℕ) : Ka i j < 1429 := by
  unfold Ka
  split_ifs
  · exact a4_lt _
  · norm_num

theorem Krow_dig (i j : ℕ) (hj : j < 279) : dig wR (Krow i) j = Ka i j := by
  unfold Krow
  rw [dig_pack wR_pos _ (fun x hx => ?_) j]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    simp
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact lt_of_lt_of_le (Ka_lt i y) p_le_wR

theorem Krow_bnd (i : ℕ) : Bnd wR 1428 (Krow i) := by
  unfold Krow
  refine bnd_pack wR_pos (by unfold wR; norm_num) _ (fun x hx => ?_)
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  have := Ka_lt i y
  omega

theorem FKlist_length : FKlist.length = 315 := by simp [FKlist]

theorem FKlist_getD (i : ℕ) (hi : i < 315) : FKlist.getD i 0 = filtW (Krow i) := by
  unfold FKlist
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]

theorem FK_spec (i : ℕ) (hi : i < 315) (k : ℕ) (hk : k < 232) :
    (dig wR (FKlist.getD i 0) k : ZMod 1429) =
      ∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) * (Ka i (35 + k + v) : ZMod 1429) := by
  rw [FKlist_getD i hi, filtW_dig (Krow_bnd i) k hk]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  have := Finset.mem_range.mp hv
  rw [Krow_dig i _ (by omega)]

theorem gd_zero : Gd (0 : ℚ) 0 := by simpa using gd_natCast 0

theorem gd_kernel (i : ℕ) (hi : i < 315) (j : ℕ) :
    Gd (4 * OAI.InternalCatalan.centralCoeffKernel ((i : ℤ) - j)) (Ka i j : ZMod 1429) := by
  unfold Ka
  by_cases hji : j ≤ i
  · rw [if_pos hji]
    by_cases he : (i - j) % 2 = 0
    · obtain ⟨l, hl⟩ : ∃ l, i - j = 2 * l := ⟨(i - j) / 2, by omega⟩
      have hd : ((i : ℤ) - j) = 2 * (l : ℤ) := by omega
      rw [hd, OAI.InternalCatalan.centralCoeffKernel_two_mul]
      have h := (gd_natCast 4).mul (gd_cc l (by omega))
      refine h.congr ?_
      unfold a4
      rw [hl, if_pos (by omega), show 2 * l / 2 = l by omega, ZMod.natCast_mod]
      push_cast
      rfl
    · rw [OAI.InternalCatalan.centralCoeffKernel_of_odd (by omega)]
      have : a4 (i - j) = 0 := by unfold a4; rw [if_neg he]
      rw [this]
      simpa using gd_zero
  · rw [if_neg hji, OAI.InternalCatalan.centralCoeffKernel_of_neg (by omega)]
    simpa using gd_zero

theorem gd_rawL (r : ℕ) (hr : r < 233) (j : ℕ) :
    Gd (rawCatalanCoeffRat g239 1 r j)
      (∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) * (Ka i j : ZMod 1429)) := by
  unfold rawCatalanCoeffRat
  have hH : Parameters.H g239 1 = 315 := rfl
  rw [hH]
  refine Gd.sum _ _ _ (fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have h1 := gd_intCast ((rowP g239 1 r).coeff i)
  rw [← Prow_spec r hr i hi'] at h1
  exact h1.mul (gd_kernel i hi' j)

theorem gd_filteredL (r : ℕ) (hr : r < 233) (k : ℕ) :
    Gd (filteredCatalanCoeffRat g239 1 r k)
      (∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) *
        ∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) * (Ka i (35 + k + v) : ZMod 1429)) := by
  unfold filteredCatalanCoeffRat
  have hq : Parameters.q g239 1 + 1 = 13 := rfl
  have hb : Parameters.b g239 1 = 35 := rfl
  rw [hq, hb]
  exact Gd.sum _ _ _ (fun v hv => (gd_filterCoeff v).mul (gd_rawL r hr _))

theorem L_getD (r : ℕ) (hr : r < 233) :
    Llist.getD r 0 = prodW 232 (decode wR 315 (Prow r)) FKlist := by
  unfold Llist
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]
  simp only [Option.map_some, Option.getD_some]

theorem L_spec (r : ℕ) (hr : r < 233) (k : ℕ) (hk : k < 232) :
    (dig wR (Llist.getD r 0) k : ZMod 1429) =
      ∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) * (dig wR (FKlist.getD i 0) k : ZMod 1429) := by
  rw [L_getD r hr, prodW_dig (decode wR 315 (Prow r)) FKlist
    (by rw [decode_length, FKlist_length]) (by simp [decode_length])
    (decode_mem_le _ _ (Prow_bnd r hr))
    (fun w hw => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
      exact bnd_filtW _) 232 k hk, decode_length]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [decode_getD _ _ _ _ (Finset.mem_range.mp hi)]

theorem filteredL_spec (r : ℕ) (hr : r < 233) (k : ℕ) (hk : k < 232) :
    Gd (filteredCatalanCoeffRat g239 1 r k) (dig wR (Llist.getD r 0) k : ZMod 1429) := by
  refine (gd_filteredL r hr k).congr ?_
  rw [L_spec r hr k hk]
  have hs : ∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) *
        (dig wR (FKlist.getD i 0) k : ZMod 1429) =
      ∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) *
        ∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) * (Ka i (35 + k + v) : ZMod 1429) :=
    Finset.sum_congr rfl (fun i hi => by rw [FK_spec i (Finset.mem_range.mp hi) k hk])
  rw [hs]
  exact swap_sum (fun v => (fcoef v : ZMod 1429)) (fun i => (dig wR (Prow r) i : ZMod 1429))
    (fun i v => (Ka i (35 + k + v) : ZMod 1429))

end CatalanCore.GNV.Witness
