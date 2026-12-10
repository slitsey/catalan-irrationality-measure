module

public import CatalanCore.GNV.Witness.Seed0Core
public import CatalanCore.GNV.Witness.Seed0DataB
public import CatalanCore.GNV.Witness.Seed0DataL
public import CatalanCore.GNV.Witness.Seed0DataS
public import CatalanCore.GNV.Witness.Seed0DataMT
public import CatalanCore.GNV.Witness.Seed0DataLUB
public import CatalanCore.GNV.Witness.Seed0DataLUT
public import CatalanCore.GNV.Witness.Seed0PS00
public import CatalanCore.GNV.Witness.Seed0PS01
public import CatalanCore.GNV.Witness.Seed0PS02
public import CatalanCore.GNV.Witness.Seed0PS03
public import CatalanCore.GNV.Witness.Seed0PS04
public import CatalanCore.GNV.Witness.Seed0PS05
public import CatalanCore.GNV.Witness.Seed0PS06
public import CatalanCore.GNV.Witness.Seed0PS07
public import CatalanCore.GNV.Witness.Seed0PS08
public import CatalanCore.GNV.Witness.Seed0PS09
public import CatalanCore.GNV.Witness.Seed0PM00
public import CatalanCore.GNV.Witness.Seed0PM01
public import CatalanCore.GNV.Witness.Seed0PM02
public import CatalanCore.GNV.Witness.Seed0PM03
public import CatalanCore.GNV.Witness.Seed0PM04
public import CatalanCore.GNV.Witness.Seed0PM05
public import CatalanCore.GNV.Witness.Seed0PM06
public import CatalanCore.GNV.Witness.Seed0PM07
public import CatalanCore.GNV.Witness.Seed0PM08
public import CatalanCore.GNV.Witness.Seed0PH00
public import CatalanCore.GNV.Witness.Seed0PH01
public import CatalanCore.GNV.Witness.Seed0PH02
public import CatalanCore.GNV.Witness.Seed0PH03
public import CatalanCore.GNV.Witness.Seed0PH04
public import CatalanCore.GNV.Witness.Seed0PH05
public import CatalanCore.GNV.Witness.Seed0PH06
public import CatalanCore.GNV.Witness.Seed0PH07
public import CatalanCore.GNV.Witness.Seed0PH08
public import CatalanCore.GNV.Witness.Seed0PB00
public import CatalanCore.GNV.Witness.Seed0PB01
public import CatalanCore.GNV.Witness.Seed0PB02
public import CatalanCore.GNV.Witness.Seed0PB03
public import CatalanCore.GNV.Witness.Seed0PB04
public import CatalanCore.GNV.Witness.Seed0PB05
public import CatalanCore.GNV.Witness.Seed0PB06
public import CatalanCore.GNV.Witness.Seed0PB07
public import CatalanCore.GNV.Witness.Seed0PB08
public import CatalanCore.GNV.Witness.Seed0PB09
public import CatalanCore.GNV.Witness.Seed0PT00
public import CatalanCore.GNV.Witness.Seed0PT01
public import CatalanCore.GNV.Witness.Seed0PT02
public import CatalanCore.GNV.Witness.Seed0PT03
public import CatalanCore.GNV.Witness.Seed0PT04
public import CatalanCore.GNV.Witness.Seed0PT05
public import CatalanCore.GNV.Witness.Seed0PT06
public import CatalanCore.GNV.Witness.Seed0PT07
public import CatalanCore.GNV.Witness.Seed0PT08
public import CatalanCore.GNV.Witness.BindingPivot

/-!
# G239 seed `sigma = 0`: `resSeed g239 1429 0 = stored 0`

The certificate matrices are the packed row lists of the `Seed0Data*` modules; every identity of
`BindingCertP` is a theorem of this module, the five matrix products from per-entry packed dot
products, in blocks of rows checked by the `Seed0P*` modules.  The raw rows `hB`, `hL` are
hypotheses (shared stage A).
-/

@[expose] public section

open scoped BigOperators
open Polynomial Matrix CatalanCore.Linalg.PackedMatrix
open CatalanMeasure.Parametric CatalanCore.GNV.Witness.PencilW

namespace CatalanCore.GNV.Witness.Seed0

theorem rows_S : ∀ i < 232, rowDots 232 (Brows.getD i 0) Scols = negURow i :=
  all_blocks [(0, 24), (24, 24), (48, 24), (72, 24), (96, 24), (120, 24), (144, 24), (168, 24), (192, 24), (216, 16)] (by decide +kernel) (by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [solve_0, solve_24, solve_48, solve_72, solve_96, solve_120, solve_144, solve_168, solve_192, solve_216])

theorem rows_M : ∀ i < 211, rowDots 232 ((Lrows.drop 21).getD i 0) Scols = dec 211 (Mrows.getD i 0) :=
  all_blocks [(0, 24), (24, 24), (48, 24), (72, 24), (96, 24), (120, 24), (144, 24), (168, 24), (192, 19)] (by decide +kernel) (by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [trans_0, trans_24, trans_48, trans_72, trans_96, trans_120, trans_144, trans_168, trans_192])

theorem rows_H : ∀ i < 211, rowDots 211 (Mrows.getD i 0) Tcols = compRow Trows clist i :=
  all_blocks [(0, 24), (24, 24), (48, 24), (72, 24), (96, 24), (120, 24), (144, 24), (168, 24), (192, 19)] (by decide +kernel) (by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [comp_0, comp_24, comp_48, comp_72, comp_96, comp_120, comp_144, comp_168, comp_192])

theorem rows_B : ∀ i < 232, rowDots 232 (LBrows.getD i 0) UBcols = dec 232 (Brows.getD (permN i) 0) :=
  all_blocks [(0, 24), (24, 24), (48, 24), (72, 24), (96, 24), (120, 24), (144, 24), (168, 24), (192, 24), (216, 16)] (by decide +kernel) (by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [baselu_0, baselu_24, baselu_48, baselu_72, baselu_96, baselu_120, baselu_144, baselu_168, baselu_192, baselu_216])

theorem rows_T : ∀ i < 211, rowDots 211 (LTrows.getD i 0) UTcols = dec 211 (Trows.getD i 0) :=
  all_blocks [(0, 24), (24, 24), (48, 24), (72, 24), (96, 24), (120, 24), (144, 24), (168, 24), (192, 19)] (by decide +kernel) (by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [cyclu_0, cyclu_24, cyclu_48, cyclu_72, cyclu_96, cyclu_120, cyclu_144, cyclu_168, cyclu_192])

/-! ### The matrices -/

def Bm : Matrix (Fin 232) (Fin 232) (ZMod 1429) := mx 232 232 Brows
def Lm : Matrix (Fin 232) (Fin 232) (ZMod 1429) := mx 232 232 Lrows
def Sm : Matrix (Fin 232) (Fin 211) (ZMod 1429) := mx 232 211 Srows
def Um : Matrix (Fin 232) (Fin 211) (ZMod 1429) :=
  Matrix.of fun i j => if j.val = absd i.val then 1 else 0
def Vm : Matrix (Fin 211) (Fin 232) (ZMod 1429) := mx 211 232 (Lrows.drop 21)
def Mm : Matrix (Fin 211) (Fin 211) (ZMod 1429) := mx 211 211 Mrows
def Tm : Matrix (Fin 211) (Fin 211) (ZMod 1429) := mx 211 211 Trows
def coeffv : Fin 211 → ZMod 1429 := fun i => ((clist.getD i.val 0 : ℕ) : ZMod 1429)
def LBm : Matrix (Fin 232) (Fin 232) (ZMod 1429) := mx 232 232 LBrows
def UBm : Matrix (Fin 232) (Fin 232) (ZMod 1429) := mx 232 232 UBrows
def LTm : Matrix (Fin 211) (Fin 211) (ZMod 1429) := mx 211 211 LTrows
def UTm : Matrix (Fin 211) (Fin 211) (ZMod 1429) := mx 211 211 UTrows

def piSwap : Equiv.Perm (Fin 232) := Equiv.swap (⟨119, by decide⟩ : Fin 232) ⟨120, by decide⟩

theorem piSwap_val (i : Fin 232) : (piSwap i).val = permN i.val := by
  simp only [piSwap, Equiv.swap_apply_def, permN]
  split_ifs <;> simp_all [Fin.ext_iff]

theorem Wf_drop {m n : ℕ} {A : List ℕ} (h : Wf (m + 21) n A) : Wf m n (A.drop 21) := by
  refine ⟨by rw [List.length_drop, h.1]; omega, fun w hw => h.2 w (List.mem_of_mem_drop hw)⟩

/-! ### The identities -/

theorem negURow_getD (i j : ℕ) (hj : j < 211) :
    (negURow i).getD j 0 = if j = absd i then 1428 else 0 := by
  rw [negURow, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

theorem h1428 : (1428 : ZMod 1429) = -1 := by decide

theorem hS : Bm * Sm = -Um := by
  refine mulMx_eq (by norm_num) (by norm_num) Brows_wf Srows_wf Scols_eq _ negURow ?_ rows_S
  intro i j
  rw [negURow_getD _ _ j.isLt]
  simp only [Um, Matrix.neg_apply, Matrix.of_apply]
  split_ifs <;> simp [h1428]

theorem hVS : Vm * Sm = Mm := by
  refine mulMx_eq (by norm_num) (by norm_num) (Wf_drop Lrows_wf) Srows_wf Scols_eq _
    (fun i => dec 211 (Mrows.getD i 0)) ?_ rows_M
  intro i j
  rw [Mm, mx_eq_dec]

theorem hMT : Mm * Tm = Tm * companion coeffv := by
  have hdot (i : Fin 211) : ∑ m : Fin 211, Tm i m * coeffv m =
      (((rowDots 211 (Trows.getD i.val 0) [packNat R clist.reverse]).headD 0 : ℕ) : ZMod 1429) := by
    have h := dot_entry (n := 211) (by norm_num) (by norm_num) (Trows.getD i.val 0)
      (Trows_wf.2 _ (Trows_wf.getD_mem i.isLt)).1 (Trows_wf.2 _ (Trows_wf.getD_mem i.isLt)).2
      clist clist_ok.1 clist_ok.2
    simp only [rowDots, forceNat_eq, List.map_cons, List.map_nil, List.headD_cons]
    rw [h]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Tm, coeffv, mx_eq_dec]
  refine mulMx_eq (by norm_num) (by norm_num) Mrows_wf Trows_wf Tcols_eq _ (compRow Trows clist) ?_
    rows_H
  intro i j
  by_cases hj : j.val < 210
  · rw [mul_companion_shift (k := 210) Tm coeffv i j hj, Tm, mx_eq_dec]
    simp only [compRow]
    rw [List.getD_append _ _ _ _ (by simp [dec_length]; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]
  · have hj' : j = Fin.last 210 := Fin.ext (by have := j.isLt; simp; omega)
    subst hj'
    rw [mul_companion_last, hdot]
    have hlen : ((dec 211 (Trows.getD i.val 0)).drop 1).length = 210 := by simp [dec_length]
    have hl : (compRow Trows clist i.val).getD 210 0 = (1429 - (rowDots 211 (Trows.getD i.val 0)
        [packNat R clist.reverse]).headD 0) % 1429 := by
      unfold compRow
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self]
      rfl
    rw [Fin.val_last, hl]
    have hx : (rowDots 211 (Trows.getD i.val 0) [packNat R clist.reverse]).headD 0 < 1429 := by
      simp only [rowDots, forceNat_eq, List.map_cons, List.map_nil, List.headD_cons]
      exact Nat.mod_lt _ (by norm_num)
    have h0 : (1429 : ZMod 1429) = 0 := by decide
    rw [ZMod.natCast_mod, Nat.cast_sub hx.le]
    simp [h0]

theorem hUV : Lm = Um * Vm := by
  ext i j
  have hlt : absd i.val < 211 := by
    have := i.isLt; unfold absd; split_ifs <;> omega
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨absd i.val, hlt⟩ : Fin 211)]
  · simp only [Um, Vm, Lm, mx, Matrix.of_apply, if_true, one_mul]
    have hrow : Lrows.getD i.val 0 = Lrows.getD (21 + absd i.val) 0 := by
      by_cases h : i.val < 21
      · have := Lrows_pairs i.val (List.mem_range.mpr h)
        rw [this]
        congr 1
        unfold absd; rw [if_pos h]; omega
      · unfold absd; rw [if_neg h]; congr 1; omega
    rw [hrow]
    congr 3
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  · intro x _ hx
    have : x.val ≠ absd i.val := fun h => hx (Fin.ext h)
    simp [Um, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hBLU : Bm.submatrix piSwap id = LBm * UBm := by
  refine (mulMx_eq (by norm_num) (by norm_num) LBrows_wf UBrows_wf UBcols_eq _
    (fun i => dec 232 (Brows.getD (permN i) 0)) ?_ rows_B).symm
  intro i j
  show Bm (piSwap i) j = _
  rw [Bm, mx_eq_dec, piSwap_val]

theorem hTLU : Tm = LTm * UTm := by
  refine (mulMx_eq (by norm_num) (by norm_num) LTrows_wf UTrows_wf UTcols_eq _
    (fun i => dec 211 (Trows.getD i 0)) ?_ rows_T).symm
  intro i j
  rw [Tm, mx_eq_dec]

theorem hb0 : (((Equiv.Perm.sign piSwap : ℤˣ) : ℤ) : ZMod 1429) *
    ((∏ i, LBm i i) * ∏ i, UBm i i) = 399 := by
  have hs : Equiv.Perm.sign piSwap = -1 := by
    apply Equiv.Perm.sign_swap
    simp [Fin.ext_iff]
  have hd := congrArg (Nat.cast : ℕ → ZMod 1429) diagB
  rw [ZMod.natCast_mod, Nat.cast_mul] at hd
  rw [hs, LBm, UBm, prod_diag_mx, prod_diag_mx, hd]
  decide

theorem hTunit : (∏ i, LTm i i) * ∏ i, UTm i i ≠ 0 := by
  rw [LTm, UTm, prod_diag_mx, prod_diag_mx, ← Nat.cast_mul, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact diagT (Nat.mod_eq_zero_of_dvd h)

/-! ### The stored polynomial -/

def qc (j : ℕ) : ZMod 1429 := if j = 211 then 1 else ((clist.getD j 0 : ℕ) : ZMod 1429)

theorem stored_data : ∀ n ∈ List.range 212,
    (((G239Stored.ints0.getD n 0 : ℤ)) : ZMod 1429) = 399 * qc (211 - n) := by decide +kernel

theorem ints0_length : G239Stored.ints0.length = 212 := by decide +kernel

theorem Qcoeff (j : ℕ) :
    ((X : (ZMod 1429)[X]) ^ 211 + ∑ i : Fin 211, C (coeffv i) * X ^ i.val).coeff j =
      if j ≤ 211 then qc j else 0 := by
  rw [coeff_add, coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : j < 211
  · rw [Finset.sum_eq_single (⟨j, h⟩ : Fin 211)]
    · simp [qc, h.ne, h.le, coeffv]
    · intro x _ hx
      have : j ≠ x.val := fun e => hx (Fin.ext e.symm)
      simp [this]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [Finset.sum_eq_zero]
    · by_cases h2 : j = 211
      · subst h2; simp [qc]
      · simp [h2, show ¬ j ≤ 211 by omega]
    · intro x _
      have : j ≠ x.val := by have := x.isLt; omega
      simp [this]

theorem hstored : G239Stored.stored 0 = C (399 : ZMod 1429) *
    ((X : (ZMod 1429)[X]) ^ (210 + 1) + ∑ i : Fin (210 + 1), C (coeffv i) * X ^ i.val).reverse := by
  set Q : (ZMod 1429)[X] := (X : (ZMod 1429)[X]) ^ 211 + ∑ i : Fin 211, C (coeffv i) * X ^ i.val
  have hdeg : Q.natDegree = 211 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [Qcoeff, if_neg (by omega)]
    · rw [Qcoeff, if_pos le_rfl]; simp [qc]
  show _ = C (399 : ZMod 1429) * Q.reverse
  ext n
  rw [coeff_C_mul, coeff_reverse, hdeg, G239Stored.stored_coeff]
  simp only [G239Stored.storedInts, Matrix.cons_val_zero]
  by_cases hn : n ≤ 211
  · rw [revAt_le hn, Qcoeff, if_pos (by omega)]
    have := stored_data n (List.mem_range.mpr (by omega))
    rw [this]
  · rw [revAt_eq_self_of_lt (by omega), Qcoeff, if_neg (by omega),
      List.getD_eq_default _ _ (by rw [ints0_length]; omega)]
    simp

/-! ### The theorem -/

theorem seed0_binding
    (hB : ∀ r c : Fin g239.n0, Bm r c = bres g239 1429 r.val c +
      (0 : ZMod 1429) * bres g239 1429 (r.val + 1) c)
    (hL : ∀ r c : Fin g239.n0, Lm r c = lres g239 1429 r.val c +
      (0 : ZMod 1429) * lres g239 1429 (r.val + 1) c) :
    resSeed g239 1429 (0 : ZMod 1429) = G239Stored.stored 0 :=
  CatalanCore.GNV.Witness.BindingCertP.resSeed_eq
    { hsize := by decide
      B := Bm, L := Lm, hB := hB, hL := hL
      U := Um, S := Sm, V := Vm, hUV := hUV, hS := hS
      T := Tm, coeff := coeffv, hsim := (congrArg (fun X => X * Tm) hVS).trans hMT
      pi := piSwap, LB := LBm, UB := UBm
      hLB := fun i j h => mx_lower LB_tri i j h
      hUB := fun i j h => mx_upper UB_tri i j h
      hBLU := hBLU, b0 := 399, hb0 := hb0
      LT := LTm, UT := UTm
      hLT := fun i j h => mx_lower LT_tri i j h
      hUT := fun i j h => mx_upper UT_tri i j h
      hTLU := hTLU, hTunit := hTunit, hstored := hstored }

#print axioms seed0_binding

end CatalanCore.GNV.Witness.Seed0
