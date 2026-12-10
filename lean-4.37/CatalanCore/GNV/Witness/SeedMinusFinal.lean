module

public import CatalanCore.GNV.GFamily
public import CatalanCore.GNV.Witness.Binding
public import CatalanCore.GNV.Witness.SeedMinusGlue
public import CatalanCore.GNV.Witness.SeedMinusStoredEq
public import CatalanCore.GNV.Witness.SeedMinusBData
public import CatalanCore.GNV.Witness.SeedMinusLData
public import CatalanCore.GNV.Witness.SeedMinusSData
public import CatalanCore.GNV.Witness.SeedMinusRData
public import CatalanCore.GNV.Witness.SeedMinusTData
public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw
public import CatalanCore.GNV.Witness.SeedMinusUBData
public import CatalanCore.GNV.Witness.SeedMinusUTData
public import CatalanCore.GNV.Witness.SeedMinusP1Whole
public import CatalanCore.GNV.Witness.SeedMinusP2Whole
public import CatalanCore.GNV.Witness.SeedMinusP3Whole
public import CatalanCore.GNV.Witness.SeedMinusP4Whole
public import CatalanCore.GNV.Witness.SeedMinusP5Whole

/-!
# Seed minus (sigma = -1) binding at the prime 1429

`resSeed g239 1429 (-1) = G239Stored.stored 2`, from the kernel-checked packed matrix products
`B S = -U`, `V S = M`, `M T = T C`, `B = LB UB`, `T = LT UT`, the proportionality of the
displacement rows (`hUV`), the diagonal products and the stored list.  The raw rows `B` and `L`
(`SeedMinus.BData.mat`, `SeedMinus.LData.mat`) are tied to the source by the hypotheses `hB`, `hL`
(shared stage A).
-/

@[expose] public section
set_option maxRecDepth 8000
open scoped BigOperators
open Polynomial CatalanCore.GNV CatalanMeasure.Parametric

namespace CatalanCore.GNV.Witness.SeedMinus

/-- The selector `U` as naturals: row `i < 21` carries `-1 = 1428` at column `20 - i`, the other
rows carry `1` at column `i - 21`. -/
def unat (i k : ℕ) : ℕ :=
  if i < 21 then (if k = 20 - i then 1428 else 0) else (if k = i - 21 then 1 else 0)

noncomputable def Um : Matrix (Fin 232) (Fin 211) F := Matrix.of fun i k => ((unat i.val k.val : ℕ) : F)

noncomputable def Vrows : List (Vec 232 false) := LData.rows.drop 21

theorem Vrows_length : Vrows.length = 211 := by decide +kernel

noncomputable def Vm : Matrix (Fin 211) (Fin 232) F :=
  rowMatrix fun k : Fin 211 => Vrows[k.val]'(by rw [Vrows_length]; exact k.isLt)

noncomputable def Lget (i j : ℕ) : ℕ := ((LData.rows.map Vec.raw).getD i []).getD j 0
noncomputable def Tget (i l : ℕ) : ℕ := ((TData.cols.map Vec.raw).getD l []).getD i 0
noncomputable def UBget (i j : ℕ) : ℕ := ((UBData.cols.map Vec.raw).getD j []).getD i 0
noncomputable def UTget (i j : ℕ) : ℕ := ((UTData.cols.map Vec.raw).getD j []).getD i 0

/-! ### Row-form checks

Every entrywise fact below is checked one row (or column) at a time by a structural walk, so each
`decide +kernel` costs O(rows x length) instead of O(rows x length^2) list lookups. -/

/-- Indexed `all` over a list, structural on the list. -/
def allIdx {α : Type} (p : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | k, a :: l => p k a && allIdx p (k + 1) l

theorem allIdx_getElem {α : Type} (p : ℕ → α → Bool) :
    ∀ (l : List α) (k i : ℕ) (hi : i < l.length), allIdx p k l = true → p (k + i) l[i] = true
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: l, k, 0, _, h => by
      simp only [allIdx, Bool.and_eq_true] at h
      simpa using h.1
  | a :: l, k, i + 1, hi, h => by
      simp only [allIdx, Bool.and_eq_true] at h
      have hi' : i < l.length := by simpa using hi
      have h2 := allIdx_getElem p l (k + 1) i hi' h.2
      rw [show k + (i + 1) = k + 1 + i by omega]
      simpa using h2

theorem allIdx_get0 {α : Type} (p : ℕ → α → Bool) (l : List α) (h : allIdx p 0 l = true)
    (i : ℕ) (hi : i < l.length) : p i l[i] = true := by
  simpa using allIdx_getElem p l 0 i hi h

/-- Rows of checked lists: every row has length `n` and every entry passes `q`. -/
theorem rows_entries {α : Type} (rows : List α) (out : α → List ℕ) (n : ℕ)
    (q : ℕ → ℕ → ℕ → Bool)
    (h : allIdx (fun i r => decide ((out r).length = n) && allIdx (q i) 0 (out r)) 0 rows = true)
    (i : ℕ) (hi : i < rows.length) (j : ℕ) (hj : j < n) :
    q i j ((out rows[i]).getD j 0) = true := by
  have h1 := allIdx_get0 _ rows h i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have hj' : j < (out rows[i]).length := by rw [h1.1]; exact hj
  rw [List.getD_eq_getElem _ _ hj']
  exact allIdx_get0 _ _ h1.2 j hj'

/-- A column list is the transpose of a row list, checked one column at a time. -/
def colsRows : List (List ℕ) → List (List ℕ) → Bool
  | [], _ => true
  | c :: cs, rows => decide (c = rows.map (fun r => r.headD 0)) && colsRows cs (rows.map List.tail)

theorem getD_map_headD : ∀ (rows : List (List ℕ)) (i : ℕ),
    (rows.map (fun r => r.headD 0)).getD i 0 = (rows.getD i []).getD 0 0
  | [], i => by simp
  | r :: rs, 0 => by cases r <;> simp
  | r :: rs, i + 1 => by simpa using getD_map_headD rs i

theorem getD_map_tail : ∀ (rows : List (List ℕ)) (i : ℕ),
    (rows.map List.tail).getD i [] = (rows.getD i []).tail
  | [], i => by simp
  | r :: rs, 0 => by simp
  | r :: rs, i + 1 => by simpa using getD_map_tail rs i

theorem getD_tail (r : List ℕ) (l : ℕ) : r.tail.getD l 0 = r.getD (l + 1) 0 := by
  cases r <;> simp

theorem colsRows_getD : ∀ (cols rows : List (List ℕ)), colsRows cols rows = true →
    ∀ l < cols.length, ∀ i, (cols.getD l []).getD i 0 = (rows.getD i []).getD l 0
  | [], _, _, l, hl, _ => absurd hl (Nat.not_lt_zero _)
  | c :: cs, rows, h, 0, _, i => by
      simp only [colsRows, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.getD_cons_zero]
      rw [h.1, getD_map_headD]
  | c :: cs, rows, h, l + 1, hl, i => by
      simp only [colsRows, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.getD_cons_succ]
      rw [colsRows_getD cs _ h.2 l (by simpa using hl) i, getD_map_tail, getD_tail]

/-- Dot product of two lists, structural. -/
def dotL : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: a, y :: b => x * y + dotL a b

theorem sum_getD_mul : ∀ (a b : List ℕ),
    ∑ l ∈ Finset.range a.length, a.getD l 0 * b.getD l 0 = dotL a b
  | [], b => by simp [dotL]
  | x :: a, [] => by simp [dotL]
  | x :: a, y :: b => by
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [sum_getD_mul a b, dotL]
      ring

theorem prod_cast_foldl : ∀ (n : ℕ) (g : ℕ → ℕ),
    (∏ i ∈ Finset.range n, ((g i : ℕ) : F)) =
      ((((List.range n).map g).foldl (fun a x => a * x % 1429) 1 : ℕ) : F)
  | 0, g => by simp
  | n + 1, g => by
      rw [Finset.prod_range_succ, prod_cast_foldl n g, List.range_succ, List.map_append,
        List.foldl_append]
      simp [ZMod.natCast_mod, Nat.cast_mul]

/-- `T` read by rows: the stored raw rows are the transpose of the checked columns. -/
theorem hTchk : colsRows (TData.cols.map Vec.raw) TRowsRaw.rows = true := by decide +kernel

theorem hTT (i l : ℕ) (hl : l < 211) : Tget i l = (TRowsRaw.rows.getD i []).getD l 0 :=
  colsRows_getD _ _ hTchk l (by rw [List.length_map, TData.cols_length]; exact hl) i

theorem Lm_apply (i j : Fin 232) : LData.mat i j = (Lget i.val j.val : F) :=
  rowMatrix_apply' LData.rows LData.rows_length i j

theorem Vm_apply (k : Fin 211) (j : Fin 232) :
    Vm k j = ((((Vrows.map Vec.raw).getD k.val []).getD j.val 0 : ℕ) : F) :=
  rowMatrix_apply' Vrows Vrows_length k j

theorem Tm_apply (i l : Fin 211) : TData.mat i l = (Tget i.val l.val : F) :=
  colMatrix_apply' TData.cols TData.cols_length i l

theorem hdrop : ∀ k : Fin 211,
    (Vrows.map Vec.raw).getD k.val [] = (LData.rows.map Vec.raw).getD (k.val + 21) [] := by
  decide +kernel

/-- Pairwise check over two lists, structural. -/
def allPair (p : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | x :: xs, y :: ys => p x y && allPair p xs ys
  | [], [] => true
  | _, _ => false

theorem allPair_getD (p : ℕ → ℕ → Bool) : ∀ (a b : List ℕ), allPair p a b = true →
    ∀ j < a.length, p (a.getD j 0) (b.getD j 0) = true
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _ => by simp [allPair] at h
  | x :: xs, y :: ys, h, 0, _ => by
      simp only [allPair, Bool.and_eq_true] at h
      simpa using h.1
  | x :: xs, y :: ys, h, j + 1, hj => by
      simp only [allPair, Bool.and_eq_true] at h
      simpa using allPair_getD p xs ys h.2 j (by simpa using hj)

theorem hL1_chk : (List.range 21).all (fun i =>
    decide (((LData.rows.map Vec.raw).getD i []).length = 232) &&
      allPair (fun x y => decide (x % 1429 = (1428 * y) % 1429))
        ((LData.rows.map Vec.raw).getD i []) ((LData.rows.map Vec.raw).getD (41 - i) [])) = true := by
  decide +kernel

theorem hL1 : ∀ i : Fin 21, ∀ j : Fin 232,
    Lget i.val j.val % 1429 = (1428 * Lget (41 - i.val) j.val) % 1429 := by
  intro i j
  have h := List.all_eq_true.mp hL1_chk i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact of_decide_eq_true (allPair_getD _ _ _ h.2 j.val (by rw [h.1]; exact j.isLt))

theorem hUV : LData.mat = Um * Vm := by
  ext i j
  rw [Matrix.mul_apply, Lm_apply]
  by_cases hi : i.val < 21
  · have hk : 20 - i.val < 211 := by omega
    rw [Finset.sum_eq_single (⟨20 - i.val, hk⟩ : Fin 211)]
    · have hd := hdrop ⟨20 - i.val, hk⟩
      have h1 := hL1 ⟨i.val, hi⟩ j
      simp only [Um, Matrix.of_apply, unat, if_pos hi, if_true, Vm_apply]
      simp only at hd
      rw [hd]
      have e : 20 - i.val + 21 = 41 - i.val := by omega
      rw [e]
      change ((Lget i.val j.val : ℕ) : F) = ((1428 : ℕ) : F) * ((Lget (41 - i.val) j.val : ℕ) : F)
      rw [← Nat.cast_mul]
      exact natCast_eq_of_mod h1
    · intro k _ hk
      have : k.val ≠ 20 - i.val := fun e => hk (Fin.ext e)
      simp [Um, unat, hi, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hk : i.val - 21 < 211 := by have := i.isLt; omega
    rw [Finset.sum_eq_single (⟨i.val - 21, hk⟩ : Fin 211)]
    · have hd := hdrop ⟨i.val - 21, hk⟩
      simp only [Um, Matrix.of_apply, unat, if_neg hi, if_true, Vm_apply]
      simp only at hd
      rw [hd]
      have e : i.val - 21 + 21 = i.val := by omega
      rw [e]
      simp [Lget]
    · intro k _ hk
      have : k.val ≠ i.val - 21 := fun e => hk (Fin.ext e)
      simp [Um, unat, hi, this]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem hneg1_chk : allIdx (fun i (r : RowCheck 232 SData.cols (radix ^ 231)) =>
    decide (r.out.length = 211) &&
      allIdx (fun j x => decide ((x + unat i j) % 1429 = 0)) 0 r.out) 0 P1Whole.allRows = true := by
  decide +kernel

theorem hneg1 : ∀ i : Fin 232, ∀ j : Fin 211,
    ((P1Whole.rowAt i).out.getD j.val 0 + unat i.val j.val) % 1429 = 0 := by
  intro i j
  have h2 : decide (((P1Whole.rowAt i).out.getD j.val 0 + unat i.val j.val) % 1429 = 0) = true :=
    rows_entries P1Whole.allRows (fun r => r.out) 211
      (fun i j x => decide ((x + unat i j) % 1429 = 0)) hneg1_chk i.val
      (by rw [P1Whole.allRows_length]; exact i.isLt) j.val j.isLt
  exact of_decide_eq_true h2

theorem hrawB : ∀ i : Fin 232, (BData.rowFn i).raw = (P1Whole.rowAt i).vec.raw := by
  decide +kernel

theorem hS : BData.mat * SData.mat = -Um := by
  have h1 := P1Whole.product
  have hB : BData.mat = rowMatrix (fun i => (P1Whole.rowAt i).vec) :=
    rowMatrix_congr hrawB
  change BData.mat * colMatrix SData.cols SData.cols_length = _
  rw [hB, h1]
  ext i j
  rw [Matrix.of_apply, Matrix.neg_apply]
  exact natCast_neg_of_mod (hneg1 i j)

theorem hrawV : ∀ i : Fin 211,
    (Vrows[i.val]'(by rw [Vrows_length]; exact i.isLt)).raw = (P2Whole.rowAt i).vec.raw := by
  decide +kernel

theorem hout2 : ∀ i : Fin 211, (P2Whole.rowAt i).out = (RData.rowFn i).raw := by
  decide +kernel

theorem hVS : Vm * SData.mat = RData.mat := by
  have h1 := P2Whole.product
  have hV : Vm = rowMatrix (fun i => (P2Whole.rowAt i).vec) := rowMatrix_congr hrawV
  change Vm * colMatrix SData.cols SData.cols_length = _
  rw [hV, h1]
  ext i j
  rw [Matrix.of_apply, hout2 i]
  rfl

noncomputable def Cf : Fin (210 + 1) → F := coeffF

theorem hrawR : ∀ i : Fin 211, (RData.rowFn i).raw = (P3Whole.rowAt i).vec.raw := by
  decide +kernel

theorem getD_take_of_lt : ∀ (l : List ℕ) (n j : ℕ), j < n → (l.take n).getD j 0 = l.getD j 0
  | [], _, _, _ => by simp
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _ => by simp
  | _ :: l, n + 1, j + 1, h => by
      simp only [List.take_succ_cons, List.getD_cons_succ]
      exact getD_take_of_lt l n j (by omega)

theorem hmid_chk : allIdx (fun i (r : RowCheck 211 TData.cols (radix ^ 210)) =>
    decide (r.out.take 210 = (TRowsRaw.rows.getD i []).drop 1)) 0 P3Whole.allRows = true := by
  decide +kernel

theorem hmid : ∀ i j : Fin 211, j.val < 210 →
    (P3Whole.rowAt i).out.getD j.val 0 = Tget i.val (j.val + 1) := by
  intro i j hj
  have h2 : decide ((P3Whole.rowAt i).out.take 210 = (TRowsRaw.rows.getD i.val []).drop 1) = true :=
    allIdx_get0 _ P3Whole.allRows hmid_chk i.val (by rw [P3Whole.allRows_length]; exact i.isLt)
  rw [← getD_take_of_lt _ 210 _ hj, of_decide_eq_true h2, hTT i.val (j.val + 1) (by omega),
    List.drop_one, getD_tail]

theorem hlast_chk : allIdx (fun i (r : RowCheck 211 TData.cols (radix ^ 210)) =>
    decide ((TRowsRaw.rows.getD i []).length = 211) &&
      decide ((r.out.getD 210 0 + dotL (TRowsRaw.rows.getD i []) coefList) % 1429 = 0))
    0 P3Whole.allRows = true := by
  decide +kernel

theorem hlast : ∀ i : Fin 211,
    ((P3Whole.rowAt i).out.getD 210 0 +
      ∑ l ∈ Finset.range 211, Tget i.val l * coefList.getD l 0) % 1429 = 0 := by
  intro i
  have h2 : (decide ((TRowsRaw.rows.getD i.val []).length = 211) &&
      decide (((P3Whole.rowAt i).out.getD 210 0 +
        dotL (TRowsRaw.rows.getD i.val []) coefList) % 1429 = 0)) = true :=
    allIdx_get0 _ P3Whole.allRows hlast_chk i.val (by rw [P3Whole.allRows_length]; exact i.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have hs : ∑ l ∈ Finset.range 211, Tget i.val l * coefList.getD l 0 =
      dotL (TRowsRaw.rows.getD i.val []) coefList := by
    rw [← sum_getD_mul, h2.1]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hTT i.val l (Finset.mem_range.mp hl)]
  rw [hs]
  exact h2.2

theorem hRT : RData.mat * TData.mat = TData.mat * PencilW.companion Cf := by
  have h1 := P3Whole.product
  have hR : RData.mat = rowMatrix (fun i => (P3Whole.rowAt i).vec) := rowMatrix_congr hrawR
  change RData.mat * colMatrix TData.cols TData.cols_length = _
  rw [hR, h1]
  ext i j
  rw [Matrix.of_apply, mul_companion]
  by_cases hj : j.val = 210
  · rw [dif_pos hj]
    have hs := natCast_neg_of_mod (hlast i)
    have hj' : j.val = 210 := hj
    rw [hj', hs]
    have e : (∑ l : Fin 211, TData.mat i l * -Cf l) =
        -(∑ l ∈ Finset.range 211, ((Tget i.val l * coefList.getD l 0 : ℕ) : F)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun l => ((Tget i.val l * coefList.getD l 0 : ℕ) : F)) 211,
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [Tm_apply]
      simp only [Cf, coeffF, Nat.cast_mul]
      ring
    rw [e, Nat.cast_sum]
  · rw [dif_neg hj, Tm_apply, hmid i j (by have := j.isLt; omega)]

theorem hsim : (Vm * SData.mat) * TData.mat = TData.mat * PencilW.companion Cf := by
  rw [hVS]; exact hRT

/-! ### The LU factors -/

noncomputable def LBm : Matrix (Fin 232) (Fin 232) F := rowMatrix fun i => (P4Whole.rowAt i).vec
noncomputable def LTm : Matrix (Fin 211) (Fin 211) F := rowMatrix fun i => (P5Whole.rowAt i).vec

theorem hout4 : ∀ i : Fin 232, (P4Whole.rowAt i).out = (BData.rowFn i).raw := by decide +kernel

theorem hBLU : BData.mat = LBm * UBData.mat := by
  have h1 := P4Whole.product
  change BData.mat = rowMatrix (fun i => (P4Whole.rowAt i).vec) *
    colMatrix UBData.cols UBData.cols_length
  rw [h1]
  ext i j
  rw [Matrix.of_apply, hout4 i]
  rfl

theorem hLB0_chk : allIdx (fun i (r : RowCheck 232 UBData.cols (radix ^ 231)) =>
    decide (r.vec.raw.length = 232) &&
      allIdx (fun j x => decide (j ≤ i) || decide (x = 0)) 0 r.vec.raw) 0 P4Whole.allRows = true := by
  decide +kernel

theorem hLB0 : ∀ i j : Fin 232, i < j → (P4Whole.rowAt i).vec.raw.getD j.val 0 = 0 := by
  intro i j hij
  have h2 : (decide (j.val ≤ i.val) || decide ((P4Whole.rowAt i).vec.raw.getD j.val 0 = 0)) = true :=
    rows_entries P4Whole.allRows (fun r => r.vec.raw) 232
      (fun i j x => decide (j ≤ i) || decide (x = 0)) hLB0_chk i.val
      (by rw [P4Whole.allRows_length]; exact i.isLt) j.val j.isLt
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h | h
  · exact absurd h (by have := Fin.lt_def.mp hij; omega)
  · exact h

theorem hUB0_chk : allIdx (fun j (c : List ℕ) =>
    decide (c.length = 232) && allIdx (fun i x => decide (i ≤ j) || decide (x = 0)) 0 c)
    0 (UBData.cols.map Vec.raw) = true := by
  decide +kernel

theorem hUB0 : ∀ i j : Fin 232, j < i → UBget i.val j.val = 0 := by
  intro i j hji
  have hj : j.val < (UBData.cols.map Vec.raw).length := by
    rw [List.length_map, UBData.cols_length]; exact j.isLt
  have h2 := rows_entries (UBData.cols.map Vec.raw) id 232
    (fun j i x => decide (i ≤ j) || decide (x = 0)) hUB0_chk j.val hj i.val i.isLt
  simp only [Bool.or_eq_true, decide_eq_true_eq, id] at h2
  rcases h2 with h | h
  · exact absurd h (by have := Fin.lt_def.mp hji; omega)
  · unfold UBget
    rw [List.getD_eq_getElem _ _ hj]
    exact h

theorem hLBdiag : ∀ i : Fin 232, (P4Whole.rowAt i).vec.raw.getD i.val 0 = 1 := by decide +kernel

theorem hUBdiag : (((List.range 232).map fun i => UBget i i).foldl (fun a x => a * x % 1429) 1) = 491 := by
  decide +kernel

theorem hout5_chk : allIdx (fun i (r : RowCheck 211 UTData.cols (radix ^ 210)) =>
    decide (r.out = TRowsRaw.rows.getD i [])) 0 P5Whole.allRows = true := by
  decide +kernel

theorem hout5 : ∀ i j : Fin 211, (P5Whole.rowAt i).out.getD j.val 0 = Tget i.val j.val := by
  intro i j
  have h2 : decide ((P5Whole.rowAt i).out = TRowsRaw.rows.getD i.val []) = true :=
    allIdx_get0 _ P5Whole.allRows hout5_chk i.val (by rw [P5Whole.allRows_length]; exact i.isLt)
  rw [of_decide_eq_true h2, hTT i.val j.val j.isLt]

theorem hTLU : TData.mat = LTm * UTData.mat := by
  have h1 := P5Whole.product
  change TData.mat = rowMatrix (fun i => (P5Whole.rowAt i).vec) *
    colMatrix UTData.cols UTData.cols_length
  rw [h1]
  ext i j
  rw [Matrix.of_apply, hout5 i j, Tm_apply]

theorem hLT0_chk : allIdx (fun i (r : RowCheck 211 UTData.cols (radix ^ 210)) =>
    decide (r.vec.raw.length = 211) &&
      allIdx (fun j x => decide (j ≤ i) || decide (x = 0)) 0 r.vec.raw) 0 P5Whole.allRows = true := by
  decide +kernel

theorem hLT0 : ∀ i j : Fin 211, i < j → (P5Whole.rowAt i).vec.raw.getD j.val 0 = 0 := by
  intro i j hij
  have h2 : (decide (j.val ≤ i.val) || decide ((P5Whole.rowAt i).vec.raw.getD j.val 0 = 0)) = true :=
    rows_entries P5Whole.allRows (fun r => r.vec.raw) 211
      (fun i j x => decide (j ≤ i) || decide (x = 0)) hLT0_chk i.val
      (by rw [P5Whole.allRows_length]; exact i.isLt) j.val j.isLt
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h | h
  · exact absurd h (by have := Fin.lt_def.mp hij; omega)
  · exact h

theorem hUT0_chk : allIdx (fun j (c : List ℕ) =>
    decide (c.length = 211) && allIdx (fun i x => decide (i ≤ j) || decide (x = 0)) 0 c)
    0 (UTData.cols.map Vec.raw) = true := by
  decide +kernel

theorem hUT0 : ∀ i j : Fin 211, j < i → UTget i.val j.val = 0 := by
  intro i j hji
  have hj : j.val < (UTData.cols.map Vec.raw).length := by
    rw [List.length_map, UTData.cols_length]; exact j.isLt
  have h2 := rows_entries (UTData.cols.map Vec.raw) id 211
    (fun j i x => decide (i ≤ j) || decide (x = 0)) hUT0_chk j.val hj i.val i.isLt
  simp only [Bool.or_eq_true, decide_eq_true_eq, id] at h2
  rcases h2 with h | h
  · exact absurd h (by have := Fin.lt_def.mp hji; omega)
  · unfold UTget
    rw [List.getD_eq_getElem _ _ hj]
    exact h

theorem hLTdiag : ∀ i : Fin 211, (P5Whole.rowAt i).vec.raw.getD i.val 0 = 1 := by decide +kernel

theorem hUTdiag : (((List.range 211).map fun i => UTget i i).foldl (fun a x => a * x % 1429) 1) ≠ 0 := by
  decide +kernel


/-! ### Diagonal products and the certificate -/

theorem prod_LB : ∏ i : Fin 232, LBm i i = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have h := hLBdiag i
  change (((P4Whole.rowAt i).vec.raw.getD i.val 0 : ℕ) : F) = 1
  rw [h]; rfl

theorem prod_LT : ∏ i : Fin 211, LTm i i = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have h := hLTdiag i
  change (((P5Whole.rowAt i).vec.raw.getD i.val 0 : ℕ) : F) = 1
  rw [h]; rfl

theorem prod_UB : (∏ i : Fin 232, UBData.mat i i) = 491 := by
  have e : ∀ i : Fin 232, UBData.mat i i = ((UBget i.val i.val : ℕ) : F) := fun i =>
    colMatrix_apply' UBData.cols UBData.cols_length i i
  rw [Finset.prod_congr rfl (fun i _ => e i),
    Fin.prod_univ_eq_prod_range (fun i => ((UBget i i : ℕ) : F)) 232, prod_cast_foldl, hUBdiag]
  simp

theorem hUTdiag_dvd : ¬ 1429 ∣ (((List.range 211).map fun i => UTget i i).foldl
    (fun a x => a * x % 1429) 1) := by
  decide +kernel

theorem prod_UT_ne : (∏ i : Fin 211, UTData.mat i i) ≠ 0 := by
  have e : ∀ i : Fin 211, UTData.mat i i = ((UTget i.val i.val : ℕ) : F) := fun i =>
    colMatrix_apply' UTData.cols UTData.cols_length i i
  rw [Finset.prod_congr rfl (fun i _ => e i),
    Fin.prod_univ_eq_prod_range (fun i => ((UTget i i : ℕ) : F)) 211, prod_cast_foldl, Ne,
    ZMod.natCast_eq_zero_iff]
  exact hUTdiag_dvd

/-- The binding certificate of the seed `sigma = -1`; `hB`, `hL` come from shared stage A. -/
noncomputable def cert [Fact (Nat.Prime 1429)]
    (hB : ∀ r c : Fin g239.n0, BData.mat r c =
      bres g239 1429 r.val c + (-1 : ZMod 1429) * bres g239 1429 (r.val + 1) c)
    (hL : ∀ r c : Fin g239.n0, LData.mat r c =
      lres g239 1429 r.val c + (-1 : ZMod 1429) * lres g239 1429 (r.val + 1) c) :
    BindingCert g239 1429 (-1 : ZMod 1429) 210 (G239Stored.stored 2) where
  hsize := by decide
  B := BData.mat
  L := LData.mat
  hB := hB
  hL := hL
  U := Um
  S := SData.mat
  V := Vm
  hUV := hUV
  hS := hS
  T := TData.mat
  coeff := Cf
  hsim := hsim
  LB := LBm
  UB := UBData.mat
  hLB := fun i j hij => by
    change (((P4Whole.rowAt i).vec.raw.getD j.val 0 : ℕ) : F) = 0
    rw [hLB0 i j hij]; rfl
  hUB := fun i j hij => by
    have e : UBData.mat i j = ((UBget i.val j.val : ℕ) : F) :=
      colMatrix_apply' UBData.cols UBData.cols_length i j
    rw [e, hUB0 i j hij]; simp
  hBLU := hBLU
  b0 := 491
  hb0 := by
    show (∏ i : Fin 232, LBm i i) * (∏ i : Fin 232, UBData.mat i i) = 491
    rw [prod_LB, one_mul, prod_UB]
  LT := LTm
  UT := UTData.mat
  hLT := fun i j hij => by
    change (((P5Whole.rowAt i).vec.raw.getD j.val 0 : ℕ) : F) = 0
    rw [hLT0 i j hij]; rfl
  hUT := fun i j hij => by
    have e : UTData.mat i j = ((UTget i.val j.val : ℕ) : F) :=
      colMatrix_apply' UTData.cols UTData.cols_length i j
    rw [e, hUT0 i j hij]; simp
  hTLU := hTLU
  hTunit := by
    show (∏ i : Fin 211, LTm i i) * (∏ i : Fin 211, UTData.mat i i) ≠ 0
    rw [prod_LT, one_mul]; exact prod_UT_ne
  hstored := stored_eq

/-- Seed minus (`sigma = -1`) at the witness prime 1429: the residue seed equals the stored
polynomial, given the shared stage A identification of the raw rows `B` and `L`. -/
theorem resSeed_minus [Fact (Nat.Prime 1429)]
    (hB : ∀ r c : Fin g239.n0, BData.mat r c =
      bres g239 1429 r.val c + (-1 : ZMod 1429) * bres g239 1429 (r.val + 1) c)
    (hL : ∀ r c : Fin g239.n0, LData.mat r c =
      lres g239 1429 r.val c + (-1 : ZMod 1429) * lres g239 1429 (r.val + 1) c) :
    resSeed g239 1429 (-1 : ZMod 1429) = G239Stored.stored 2 :=
  (cert hB hL).resSeed_eq

#print axioms resSeed_minus

end CatalanCore.GNV.Witness.SeedMinus
