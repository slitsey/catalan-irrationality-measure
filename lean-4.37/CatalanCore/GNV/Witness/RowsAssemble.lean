module

public import CatalanCore.GNV.Witness.RowsDataB

/-!
# Assembly of stage A (shared stage A)

`filtered_spec`: for `r < 233`, `k < 232` the rational entry `filteredEntryRat g239 0 1 r k` is
`1429`-integral and reduces to the `k`-th digit of the packed word `Blist.getD r 0`.
-/

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Polynomial CatalanMeasure.Parametric
open CatalanCore.Krisman.PrimeDilation.Carry

namespace CatalanCore.GNV.Witness

theorem gd_filterCoeff (v : ℕ) : Gd (filterCoeffRat g239 1 v) (fcoef v : ZMod 1429) := by
  unfold filterCoeffRat
  have hq : Parameters.q g239 1 = 12 := rfl
  rw [hq, fcoef_cast]
  have h1 : Gd ((-1 : ℚ) ^ v) ((-1 : ZMod 1429) ^ v) := by
    have := gd_intCast ((-1 : ℤ) ^ v)
    simpa using this
  exact h1.mul (gd_natCast _)

theorem gd_threeHalves : Gd (3 / 2 : ℚ) 716 := by
  have h2 : ((2 : ℕ) : ZMod 1429) ≠ 0 := by decide
  have h := Gd.div (gd_natCast 3) (gd_natCast 2) h2
  have e : ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = 3 / 2 := by norm_num
  rw [e] at h
  refine h.congr ?_
  rw [div_eq_iff h2]
  decide

theorem gd_raw (r : ℕ) (hr : r < 233) (j : ℕ) (hj : j < 279) :
    Gd (rawEntryRat g239 0 1 r j)
      (∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) * Mt i j -
        716 * ∑ i ∈ Finset.range 315, (dig wR (Drow r) i : ZMod 1429) * Zt i j) := by
  unfold rawEntryRat
  have hH : Parameters.H g239 1 = 315 := rfl
  rw [hH]
  simp only [mul_zero, zero_mul, add_zero]
  refine Gd.sub (Gd.sum _ _ _ (fun i hi => ?_)) (gd_threeHalves.mul (Gd.sum _ _ _ (fun i hi => ?_)))
  · have hi' := Finset.mem_range.mp hi
    have h1 := gd_intCast ((rowP g239 1 r).coeff i)
    rw [← Prow_spec r hr i hi'] at h1
    exact h1.mul (gd_Mt i hi' j hj)
  · have hi' := Finset.mem_range.mp hi
    have h1 := gd_intCast ((rowD g239 1 r).coeff i)
    rw [← Drow_spec r hr i hi'] at h1
    exact h1.mul (gd_Zt i hi' j hj)

theorem gd_filtered (r : ℕ) (hr : r < 233) (k : ℕ) (hk : k < 232) :
    Gd (filteredEntryRat g239 0 1 r k)
      (∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) *
        (∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) * Mt i (35 + k + v) -
          716 * ∑ i ∈ Finset.range 315, (dig wR (Drow r) i : ZMod 1429) * Zt i (35 + k + v))) := by
  unfold filteredEntryRat
  have hq : Parameters.q g239 1 + 1 = 13 := rfl
  have hb : Parameters.b g239 1 = 35 := rfl
  rw [hq, hb]
  exact Gd.sum _ _ _ (fun v hv => (gd_filterCoeff v).mul
    (gd_raw r hr _ (by have := Finset.mem_range.mp hv; omega)))

theorem swap_sum (F : ℕ → ZMod 1429) (P : ℕ → ZMod 1429) (M : ℕ → ℕ → ZMod 1429) :
    ∑ v ∈ Finset.range 13, F v * ∑ i ∈ Finset.range 315, P i * M i v =
      ∑ i ∈ Finset.range 315, P i * ∑ v ∈ Finset.range 13, F v * M i v := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem filtered_spec (r : ℕ) (hr : r < 233) (k : ℕ) (hk : k < 232) :
    Gd (filteredEntryRat g239 0 1 r k) (dig wR (Blist.getD r 0) k : ZMod 1429) := by
  refine (gd_filtered r hr k hk).congr ?_
  have hM : ∀ i ∈ Finset.range 315, (dig wR (FMlist.getD i 0) k : ZMod 1429) =
      ∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) * Mt i (35 + k + v) :=
    fun i hi => FM_spec i (Finset.mem_range.mp hi) k hk
  have hZ : ∀ i ∈ Finset.range 315, (dig wR (FZlist.getD i 0) k : ZMod 1429) =
      ∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) * Zt i (35 + k + v) :=
    fun i hi => FZ_spec i (Finset.mem_range.mp hi) k hk
  have hs1 : ∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) *
        (dig wR (FMlist.getD i 0) k : ZMod 1429) =
      ∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) *
        ∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) * Mt i (35 + k + v) :=
    Finset.sum_congr rfl (fun i hi => by rw [hM i hi])
  have hs2 : ∑ i ∈ Finset.range 315, (dig wR (Drow r) i : ZMod 1429) *
        (dig wR (FZlist.getD i 0) k : ZMod 1429) =
      ∑ i ∈ Finset.range 315, (dig wR (Drow r) i : ZMod 1429) *
        ∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) * Zt i (35 + k + v) :=
    Finset.sum_congr rfl (fun i hi => by rw [hZ i hi])
  rw [B_spec r hr k hk, PFM_spec r hr k hk, DFZ_spec r hr k hk, hs1, hs2]
  have e1 : ∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) *
      (∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) * Mt i (35 + k + v) -
        716 * ∑ i ∈ Finset.range 315, (dig wR (Drow r) i : ZMod 1429) * Zt i (35 + k + v)) =
      ∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) *
        ∑ i ∈ Finset.range 315, (dig wR (Prow r) i : ZMod 1429) * Mt i (35 + k + v) -
      716 * ∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) *
        ∑ i ∈ Finset.range 315, (dig wR (Drow r) i : ZMod 1429) * Zt i (35 + k + v) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have h1 := swap_sum (fun v => (fcoef v : ZMod 1429)) (fun i => (dig wR (Prow r) i : ZMod 1429))
    (fun i v => Mt i (35 + k + v))
  have h2 := swap_sum (fun v => (fcoef v : ZMod 1429)) (fun i => (dig wR (Drow r) i : ZMod 1429))
    (fun i v => Zt i (35 + k + v))
  beta_reduce at h1 h2
  rw [e1, h1, h2]

end CatalanCore.GNV.Witness
