module

public import CatalanCore.GNV.GFamily
public import CatalanCore.GNV.Witness.Binding
public import CatalanCore.GNV.Witness.Stored
public import CatalanCore.GNV.Witness.SeedPlusAlg
public import CatalanCore.GNV.Witness.SeedPlusDiag
public import CatalanCore.GNV.Witness.SeedPlusSolveU
public import CatalanCore.GNV.Witness.SeedPlusSolveWhole
public import CatalanCore.GNV.Witness.SeedPlusLTop
public import CatalanCore.GNV.Witness.SeedPlusVSWhole
public import CatalanCore.GNV.Witness.SeedPlusCoef
public import CatalanCore.GNV.Witness.SeedPlusTLast
public import CatalanCore.GNV.Witness.SeedPlusMTWhole
public import CatalanCore.GNV.Witness.SeedPlusBLUWhole
public import CatalanCore.GNV.Witness.SeedPlusTLUWhole

/-!
# The sigma = +1 binding of the G239 seed at the prime 1429

`resSeed g239 1429 1 = G239Stored.stored 1`, with the shared stage A rows `hB`, `hL` as hypotheses.
The certificate matrices are the kernel-checked packed tables of the sibling modules; this file
only reads their products as matrix identities.
-/

@[expose] public section

open Polynomial Matrix
open CatalanCore.GNV.Witness.PencilW CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedPlus

abbrev F := ZMod 1429

/-! ### The matrices -/

noncomputable def Bm : Matrix (Fin 232) (Fin 232) F :=
  lm ((SolveWhole.allRows.map RowCheck.vec).map Vec.raw)
noncomputable def Sm : Matrix (Fin 232) (Fin 211) F := cm (SolveCols.cols.map Vec.raw)

def ucolF (i : Nat) : Nat := if i < 21 then 20 - i else i - 21

noncomputable def Um : Matrix (Fin 232) (Fin 211) F :=
  fun i j => if j.val = ucolF i.val then 1 else 0

noncomputable def Lraw : List (List Nat) :=
  LTop.rows ++ (VSWhole.allRows.map RowCheck.vec).map Vec.raw
noncomputable def Lm : Matrix (Fin 232) (Fin 232) F := lm Lraw
noncomputable def Vm : Matrix (Fin 211) (Fin 232) F :=
  fun i k => Lm ⟨i.val + 21, by omega⟩ k
noncomputable def Mm : Matrix (Fin 211) (Fin 211) F := lm (VSWhole.allRows.map RowCheck.out)
noncomputable def Tm : Matrix (Fin 211) (Fin 211) F := cm (TCols.cols.map Vec.raw)
noncomputable def coeffF : Fin 211 → F := fun i => ((Coef.coef.getD i.val 0 : Nat) : F)

noncomputable def LBm : Matrix (Fin 232) (Fin 232) F :=
  lm ((BLUWhole.allRows.map RowCheck.vec).map Vec.raw)
noncomputable def UBm : Matrix (Fin 232) (Fin 232) F := cm (BLUCols.cols.map Vec.raw)
noncomputable def LTm : Matrix (Fin 211) (Fin 211) F :=
  lm ((TLUWhole.allRows.map RowCheck.vec).map Vec.raw)
noncomputable def UTm : Matrix (Fin 211) (Fin 211) F := cm (TLUCols.cols.map Vec.raw)

/-! ### `B S = -U` -/

theorem outsS : SolveWhole.allRows.map RowCheck.out =
    (List.range 232).map (fun i => SolveU.negU (ucolF i)) := by decide +kernel

theorem hS : Bm * Sm = -Um := by
  have h := SolveWhole.product
  rw [outsS] at h
  refine h.trans ?_
  ext i j
  have e1 : ((List.range 232).map (fun i => SolveU.negU (ucolF i))).getD i.val [] =
      SolveU.negU (ucolF i.val) := by
    rw [getD_map_of_lt _ _ _ _ (by simp)]
    simp
  have e2 : (SolveU.negU (ucolF i.val)).getD j.val 0 =
      if j.val = ucolF i.val then 1428 else 0 := by
    unfold SolveU.negU
    rw [getD_map_of_lt _ _ _ _ (by simp)]
    simp
  simp only [lm, Matrix.neg_apply, Um, e1, e2]
  split_ifs
  · decide
  · simp

/-! ### `L = U V` -/

theorem LTop_len : LTop.rows.length = 21 := by decide +kernel

theorem Lsym : ∀ i, i < 21 → Lraw.getD i [] = Lraw.getD (41 - i) [] := by decide +kernel

theorem Vm_eq : Vm = lm ((VSWhole.allRows.map RowCheck.vec).map Vec.raw) := by
  ext i k
  simp only [Vm, Lm, lm, Lraw]
  have h := getD_append_right' LTop.rows ((VSWhole.allRows.map RowCheck.vec).map Vec.raw) []
    i.val
  rw [LTop_len] at h
  rw [Nat.add_comm, h]

theorem hUV : Lm = Um * Vm := by
  ext i k
  rw [Matrix.mul_apply]
  have hu : ucolF i.val < 211 := by
    have := i.isLt
    unfold ucolF
    split <;> omega
  have hterm : ∀ j : Fin 211, Um i j * Vm j k =
      if j = ⟨ucolF i.val, hu⟩ then Vm j k else 0 := by
    intro j
    by_cases h : j.val = ucolF i.val
    · have : j = ⟨ucolF i.val, hu⟩ := Fin.ext h
      simp [Um, h, this]
    · have : j ≠ ⟨ucolF i.val, hu⟩ := fun e => h (congrArg Fin.val e)
      simp [Um, h, this]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  have e : Lraw.getD i.val [] = Lraw.getD (ucolF i.val + 21) [] := by
    unfold ucolF
    split_ifs with h
    · rw [Lsym i.val h]
      congr 1
      omega
    · congr 1
      omega
  simp only [Lm, Vm, lm, e]

/-! ### `V S = M` and `M T = T C` -/

theorem hVS : Vm * Sm = Mm := by
  rw [Vm_eq]
  exact VSWhole.product

theorem mul_companion {k : Nat} (T : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (c : Fin (k + 1) → F)
    (i j : Fin (k + 1)) :
    (T * companion c) i j =
      if h : j.val < k then T i ⟨j.val + 1, by omega⟩ else -∑ m, T i m * c m := by
  rw [Matrix.mul_apply]
  by_cases h : j.val < k
  · rw [dif_pos h]
    have hj : j.val ≠ k := by omega
    rw [Finset.sum_eq_single (⟨j.val + 1, by omega⟩ : Fin (k + 1))]
    · simp [companion, hj]
    · intro m _ hm
      have : m.val ≠ j.val + 1 := fun e => hm (Fin.ext e)
      simp [companion, hj, this]
    · simp
  · rw [dif_neg h]
    have hj : j.val = k := by have := j.isLt; omega
    simp [companion, hj, Finset.sum_neg_distrib]

theorem trans_entry (i m : Nat) (hi : i < 211) (hm : m < 211) :
    ((TLast.TRall.map Vec.raw).getD i []).getD m 0 =
      ((TCols.cols.map Vec.raw).getD m []).getD i 0 := by
  rw [TLast.tr_eq, transposeN_getD 211 _ i hi]
  have hl : m < (TCols.cols.map Vec.raw).length := by simp [TCols.colLen]; omega
  rw [getD_map_of_lt _ _ _ _ hl, List.getD_eq_getElem _ _ hl]

theorem outsMT : MTWhole.allRows.map RowCheck.out =
    (List.range 211).map (fun i =>
      ((TLast.TRall.map Vec.raw).getD i []).drop 1 ++ [TLast.xs.getD i 0]) := by decide +kernel

theorem leftMT : (MTWhole.allRows.map RowCheck.vec).map Vec.raw =
    VSWhole.allRows.map RowCheck.out := by decide +kernel

theorem rowLen (i : Nat) (hi : i < 211) : ((TLast.TRall.map Vec.raw).getD i []).length = 211 := by
  have : i < TLast.TRall.length := by rw [TLast.trLen]; exact hi
  rw [getD_map_of_lt _ _ _ _ (by simpa using this)]
  exact (TLast.TRall[i]).len

theorem negc_cast (m : Nat) (hm : m < 211) :
    ((Coef.negc.raw.getD m 0 : Nat) : F) = -((Coef.coef.getD m 0 : Nat) : F) := by
  have hc : ∀ c ∈ Coef.coef, c < 1429 := by
    have : Coef.coef.all (fun c => decide (c < 1429)) = true := by decide +kernel
    simpa using this
  have hlen : m < Coef.coef.length := by
    have : Coef.coef.length = 211 := by decide +kernel
    omega
  have hmem : Coef.coef.getD m 0 ∈ Coef.coef := by
    rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
  have hlt := hc _ hmem
  have : Coef.negc.raw.getD m 0 = (1429 - Coef.coef.getD m 0) % 1429 := by
    show (Coef.coef.map (fun c => (1429 - c) % 1429)).getD m 0 = _
    rw [getD_map_of_lt _ _ _ _ hlen, List.getD_eq_getElem _ _ hlen]
  rw [this, ZMod.natCast_mod, Nat.cast_sub hlt.le, ZMod.natCast_self]
  simp

theorem xs_entry (i : Nat) (hi : i < 211) :
    ((TLast.xs.getD i 0 : Nat) : F) = -∑ m : Fin 211, Tm ⟨i, hi⟩ m * coeffF m := by
  have hi' : i < TLast.TRall.length := by rw [TLast.trLen]; exact hi
  have h1 : TLast.xs.getD i 0 = dotCheck TCols.denom TLast.TRall[i] Coef.negc := by
    rw [← TLast.xs_eq, getD_map_of_lt _ _ _ _ hi']
  rw [h1, dotSound (by decide) (by decide) _ TCols.denom_eq]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have e1 : (TLast.TRall[i]).raw.getD m.val 0 = ((TLast.TRall.map Vec.raw).getD i []).getD m.val 0 := by
    rw [getD_map_of_lt _ _ _ _ hi']
  rw [e1, negc_cast m.val m.isLt, trans_entry i m.val hi m.isLt]
  simp [Tm, cm, coeffF, mul_neg]

theorem hMT : Mm * Tm = Tm * companion coeffF := by
  have h := MTWhole.product
  rw [leftMT, outsMT] at h
  refine h.trans ?_
  ext i j
  have hi := i.isLt
  have e1 : ((List.range 211).map (fun i =>
      ((TLast.TRall.map Vec.raw).getD i []).drop 1 ++ [TLast.xs.getD i 0])).getD i.val [] =
      ((TLast.TRall.map Vec.raw).getD i.val []).drop 1 ++ [TLast.xs.getD i.val 0] := by
    rw [getD_map_of_lt _ _ _ _ (by simpa using hi)]
    simp
  rw [mul_companion]
  by_cases hj : j.val < 210
  · rw [dif_pos hj]
    simp only [lm, e1]
    rw [getD_append_dropone _ _ (by rw [rowLen i.val hi]; omega)]
    simp only [Tm, cm]
    rw [trans_entry i.val (j.val + 1) hi (by omega)]
  · rw [dif_neg hj]
    have hj' : j.val = 210 := by have := j.isLt; omega
    simp only [lm, e1]
    rw [getD_append_dropone_last _ _ (j := j.val) (by rw [rowLen i.val hi]; omega)]
    exact xs_entry i.val hi

theorem hsim : (Vm * Sm) * Tm = Tm * companion coeffF := by
  rw [hVS]; exact hMT

/-! ### The LU factors -/

theorem hBLU : Bm = LBm * UBm := by
  have h := BLUWhole.product
  have e : BLUWhole.allRows.map RowCheck.out =
      (SolveWhole.allRows.map RowCheck.vec).map Vec.raw := by decide +kernel
  rw [e] at h
  exact h.symm

theorem hTLU : Tm = LTm * UTm := by
  have h := TLUWhole.product
  have e : TLUWhole.allRows.map RowCheck.out = TLast.TRall.map Vec.raw := by decide +kernel
  rw [e] at h
  have h2 : lm (TLast.TRall.map Vec.raw) = Tm := by
    ext i j
    simp only [lm, Tm, cm]
    exact congrArg (fun x : Nat => (x : F)) (trans_entry i.val j.val i.isLt j.isLt)
  rw [h2] at h
  exact h.symm

theorem lowB : lowerOK 232 ((BLUWhole.allRows.map RowCheck.vec).map Vec.raw) = true := by
  decide +kernel
theorem upB : lowerOK 232 (BLUCols.cols.map Vec.raw) = true := by decide +kernel
theorem lowT : lowerOK 211 ((TLUWhole.allRows.map RowCheck.vec).map Vec.raw) = true := by
  decide +kernel
theorem upT : lowerOK 211 (TLUCols.cols.map Vec.raw) = true := by decide +kernel

theorem hLB : ∀ i j : Fin 232, i < j → LBm i j = 0 := by
  intro i j h
  simp only [LBm, lm]
  rw [lower_zero lowB i.isLt (Fin.lt_def.mp h)]
  simp

theorem hUB : ∀ i j : Fin 232, j < i → UBm i j = 0 := by
  intro i j h
  simp only [UBm, cm]
  rw [lower_zero upB j.isLt (Fin.lt_def.mp h)]
  simp

theorem hLT : ∀ i j : Fin 211, i < j → LTm i j = 0 := by
  intro i j h
  simp only [LTm, lm]
  rw [lower_zero lowT i.isLt (Fin.lt_def.mp h)]
  simp

theorem hUT : ∀ i j : Fin 211, j < i → UTm i j = 0 := by
  intro i j h
  simp only [UTm, cm]
  rw [lower_zero upT j.isLt (Fin.lt_def.mp h)]
  simp

theorem diag_prod (n : Nat) (xs : List (List Nat)) (d : List Nat)
    (h : (List.range n).map (fun r => (xs.getD r []).getD r 0) = d) :
    ∏ i : Fin n, (((xs.getD i.val []).getD i.val 0 : Nat) : F) =
      (d.map (fun x : Nat => (x : F))).prod := by
  rw [prod_fin_range n (fun r => (((xs.getD r []).getD r 0 : Nat) : F)), ← h, List.map_map]
  rfl

theorem diagLB : (List.range 232).map (fun r =>
    (((BLUWhole.allRows.map RowCheck.vec).map Vec.raw).getD r []).getD r 0) =
    List.replicate 232 1 := by decide +kernel
theorem diagUB : (List.range 232).map (fun r =>
    ((BLUCols.cols.map Vec.raw).getD r []).getD r 0) = Diag.ubd := by decide +kernel
theorem diagLT : (List.range 211).map (fun r =>
    (((TLUWhole.allRows.map RowCheck.vec).map Vec.raw).getD r []).getD r 0) =
    List.replicate 211 1 := by decide +kernel
theorem diagUT : (List.range 211).map (fun r =>
    ((TLUCols.cols.map Vec.raw).getD r []).getD r 0) = Diag.utd := by decide +kernel

theorem foldUB : Diag.ubd.foldl mulResidue 1 = 742 := by decide +kernel
theorem foldUT : Diag.utd.foldl mulResidue 1 = 211 := by decide +kernel

theorem prodLB : ∏ i : Fin 232, LBm i i = 1 := by
  have := diag_prod 232 _ _ diagLB
  simp only [LBm, lm]
  rw [this, List.map_replicate, List.prod_replicate]
  simp

theorem prodUB : ∏ i : Fin 232, UBm i i = 742 := by
  have := diag_prod 232 _ _ diagUB
  simp only [UBm, cm]
  rw [this]
  have h := foldResidue_sound Diag.ubd 1
  rw [foldUB] at h
  simpa using h.symm

theorem prodLT : ∏ i : Fin 211, LTm i i = 1 := by
  have := diag_prod 211 _ _ diagLT
  simp only [LTm, lm]
  rw [this, List.map_replicate, List.prod_replicate]
  simp

theorem prodUT : ∏ i : Fin 211, UTm i i = 211 := by
  have := diag_prod 211 _ _ diagUT
  simp only [UTm, cm]
  rw [this]
  have h := foldResidue_sound Diag.utd 1
  rw [foldUT] at h
  simpa using h.symm

theorem ne211 : (211 : F) ≠ 0 := by decide

/-! ### The stored polynomial -/

noncomputable def gP : F[X] := (X : F[X]) ^ 211 + ∑ i : Fin 211, C (coeffF i) * X ^ i.val

theorem g_coeff (m : Nat) :
    gP.coeff m =
      if m = 211 then 1 else if m < 211 then ((Coef.coef.getD m 0 : Nat) : F) else 0 := by
  have hs : ∑ i : Fin 211, coeffF i * (if m = i.val then (1 : F) else 0) =
      if m < 211 then ((Coef.coef.getD m 0 : Nat) : F) else 0 := by
    unfold coeffF
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ((Coef.coef.getD i 0 : Nat) : F) * (if m = i then (1 : F) else 0)) 211]
    simp [Finset.sum_ite_eq]
  simp only [gP, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
  rw [hs]
  by_cases h1 : m = 211
  · subst h1; simp
  · by_cases h2 : m < 211 <;> simp [h1, h2]

theorem g_natDegree : gP.natDegree = 211 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [g_coeff]
    have h1 : N ≠ 211 := by omega
    have h2 : ¬ N < 211 := by omega
    simp [h1, h2]
  · rw [g_coeff]; simp; decide

theorem ints_ok : ∀ n, n < 212 → (((G239Stored.ints1.getD n 0 : ℤ)) : F) =
    742 * (if 211 - n = 211 then 1 else if 211 - n < 211 then
      ((Coef.coef.getD (211 - n) 0 : Nat) : F) else 0) := by decide +kernel

theorem ints_len : G239Stored.ints1.length = 212 := by decide +kernel

theorem hstored : G239Stored.stored 1 = C (742 : F) * gP.reverse := by
  ext n
  have e : G239Stored.storedInts 1 = G239Stored.ints1 := rfl
  rw [G239Stored.stored_coeff, coeff_C_mul, coeff_reverse, g_natDegree, e]
  by_cases hn : n ≤ 211
  · rw [revAt_le hn, g_coeff]
    exact ints_ok n (by omega)
  · rw [revAt_eq_self_of_lt (by omega), g_coeff]
    have h1 : n ≠ 211 := by omega
    have h2 : ¬ n < 211 := by omega
    rw [List.getD_eq_default _ _ (by rw [ints_len]; omega)]
    simp [h1, h2]

open CatalanCore.GNV in
/-- The sigma = +1 binding of the G239 seed at the prime 1429.  `hB`, `hL` are the shared stage A
statements that the certificate rows are the raw rows of the pencil. -/
theorem resSeed_plus [Fact (Nat.Prime 1429)]
    (hB : ∀ r c : Fin 232, Bm r c = bres g239 1429 r.val c + (1 : ZMod 1429) *
      bres g239 1429 (r.val + 1) c)
    (hL : ∀ r c : Fin 232, Lm r c = lres g239 1429 r.val c + (1 : ZMod 1429) *
      lres g239 1429 (r.val + 1) c) :
    resSeed g239 1429 (1 : ZMod 1429) = G239Stored.stored 1 :=
  BindingCert.resSeed_eq (P := g239) (σ := 1) (k := 210)
    { hsize := by decide
      B := Bm, L := Lm, hB := hB, hL := hL
      U := Um, S := Sm, V := Vm, hUV := hUV, hS := hS
      T := Tm, coeff := coeffF, hsim := hsim
      LB := LBm, UB := UBm, hLB := hLB, hUB := hUB, hBLU := hBLU
      b0 := 742, hb0 := by
        show (∏ i : Fin 232, LBm i i) * ∏ i : Fin 232, UBm i i = 742
        rw [prodLB, prodUB, one_mul]
      LT := LTm, UT := UTm, hLT := hLT, hUT := hUT, hTLU := hTLU
      hTunit := by
        show (∏ i : Fin 211, LTm i i) * ∏ i : Fin 211, UTm i i ≠ 0
        rw [prodLT, prodUT, one_mul]
        exact ne211
      hstored := hstored }

#print axioms resSeed_plus

end CatalanCore.GNV.Witness.SeedPlus
