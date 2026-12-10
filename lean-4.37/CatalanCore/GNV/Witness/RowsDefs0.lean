module

public import CatalanCore.GNV.Witness.RowsCheb

/-!
# Stage A: definitions and list-free lemmas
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

theorem getD_lt_of_all (L : List ℕ) (B : ℕ) (hL : ∀ x ∈ L, x < B) (hB : 0 < B) (i : ℕ) :
    L.getD i 0 < B := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hL _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact hB

theorem sum_range_map (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem zip_sum (i : ℕ) : ∀ (cs ws : List ℕ), cs.length = ws.length →
    ((cs.zip ws).map fun cw => cw.1 * dig wR cw.2 i).sum =
      ∑ j ∈ Finset.range cs.length, cs.getD j 0 * dig wR (ws.getD j 0) i := by
  intro cs
  induction cs with
  | nil => intro ws _; simp
  | cons c cs ih =>
    intro ws h
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons]
      rw [Finset.sum_range_succ', ih ws (by simpa using h)]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

def prodW (n : ℕ) (cs ws : List ℕ) : ℕ := redw wR 1429 n (lin (cs.zip ws))

theorem prodW_dig (cs ws : List ℕ) (hl : cs.length = ws.length) (h315 : cs.length ≤ 315)
    (hc : ∀ c ∈ cs, c ≤ 1428) (hw : ∀ w ∈ ws, Bnd wR 1428 w) (n k : ℕ) (hk : k < n) :
    (dig wR (prodW n cs ws) k : ZMod 1429) =
      ∑ j ∈ Finset.range cs.length,
        (cs.getD j 0 : ZMod 1429) * (dig wR (ws.getD j 0) k : ZMod 1429) := by
  have hR : 0 < wR := by unfold wR; norm_num
  unfold prodW
  rw [dig_redw (by norm_num) (by unfold wR; norm_num), if_pos hk, ZMod.natCast_mod]
  have hfst : ((cs.zip ws).map Prod.fst) = cs :=
    List.map_fst_zip (show cs.length ≤ ws.length by omega)
  have hsum : ((cs.zip ws).map Prod.fst).sum * 1428 < wR := by
    rw [hfst]
    have h1 : cs.sum ≤ cs.length • 1428 := List.sum_le_card_nsmul cs 1428 hc
    have h2 : cs.sum ≤ cs.length * 1428 := by simpa using h1
    calc cs.sum * 1428 ≤ (cs.length * 1428) * 1428 := Nat.mul_le_mul_right _ h2
      _ ≤ (315 * 1428) * 1428 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h315)
      _ < wR := by unfold wR; norm_num
  obtain ⟨_, hdig⟩ := lin_spec hR 1428 (cs.zip ws)
    (fun cw hcw => hw cw.2 (List.of_mem_zip hcw).2) hsum
  rw [hdig, zip_sum k cs ws hl]
  push_cast
  try rfl

/-- The word of the column scalars `u_j = 1/(j+1)`, `j < 278`. -/
def uW : ℕ := pack wR (invL.take 278)

/-- First row of the moment chain: `boundaryPlus j`, `j < 279`. -/
def W0M : ℕ := pack wR bPL

/-- First row of the zeta chain: `zetaRat 0 j`, `j < 279`. -/
def W0Z : ℕ := pack wR (zbL.take 279)

theorem wR_pos : 0 < wR := by unfold wR; norm_num

theorem p_le_wR : 1429 ≤ wR := by unfold wR; norm_num

theorem carry1 : (1429 - 1) + 1429 * (1429 - 1) < wR := by unfold wR; norm_num

theorem bnd_uW : Bnd wR (1429 - 1) uW :=
  bnd_pack wR_pos (by unfold wR; norm_num) _ (fun x hx => by
    have := chk_lt.1 x (List.mem_of_mem_take hx); omega)

theorem bnd_W0M : Bnd wR (1429 - 1) W0M :=
  bnd_pack wR_pos (by unfold wR; norm_num) _ (fun x hx => by
    have := chk_lt.2.2.2.2.1 x hx; omega)

theorem bnd_W0Z : Bnd wR (1429 - 1) W0Z :=
  bnd_pack wR_pos (by unfold wR; norm_num) _ (fun x hx => by
    have := chk_lt.2.2.2.2.2.2 x (List.mem_of_mem_take hx); omega)

theorem take_getD (L : List ℕ) (n j : ℕ) (hj : j < n) : (L.take n).getD j 0 = L.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]

/-- `(-1)^v C(12, v)` mod `1429`. -/
def fcoef (v : ℕ) : ℕ :=
  if v % 2 = 0 then Nat.choose 12 v % 1429 else (1429 - Nat.choose 12 v % 1429) % 1429

theorem fcoef_lt (v : ℕ) : fcoef v < 1429 := by
  unfold fcoef
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · exact Nat.mod_lt _ (by norm_num)

theorem fcoef_cast (v : ℕ) : (fcoef v : ZMod 1429) = (-1) ^ v * (Nat.choose 12 v : ZMod 1429) := by
  unfold fcoef
  have hlt := Nat.mod_lt (Nat.choose 12 v) (by norm_num : 0 < 1429)
  split_ifs with h
  · rw [ZMod.natCast_mod]
    have : (-1 : ZMod 1429) ^ v = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, v = 2 * k := ⟨v / 2, by omega⟩
      rw [hk, pow_mul]; simp
    rw [this, one_mul]
  · rw [ZMod.natCast_mod, Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_mod]
    have : (-1 : ZMod 1429) ^ v = -1 := by
      obtain ⟨k, hk⟩ : ∃ k, v = 2 * k + 1 := ⟨v / 2, by omega⟩
      rw [hk, pow_succ, pow_mul]; simp
    rw [this]; ring

theorem fcoef_sum : ((List.range 13).map fcoef).sum * 1428 < wR := by decide +kernel

/-- One row of `F_M` (or `F_Z`): the 13-tap filter of a 279-digit row, 232 digits. -/
def filtW (W : ℕ) : ℕ :=
  redw wR 1429 232 (lin ((List.range 13).map fun v => (fcoef v, W / wR ^ (35 + v))))

theorem filtW_dig {W : ℕ} (hW : Bnd wR 1428 W) (k : ℕ) (hk : k < 232) :
    (dig wR (filtW W) k : ZMod 1429) =
      ∑ v ∈ Finset.range 13, (fcoef v : ZMod 1429) * (dig wR W (35 + k + v) : ZMod 1429) := by
  unfold filtW
  rw [dig_redw (by norm_num) p_le_wR, if_pos hk, ZMod.natCast_mod]
  have hb : ∀ cw ∈ (List.range 13).map (fun v => (fcoef v, W / wR ^ (35 + v))), Bnd wR 1428 cw.2 := by
    intro cw hcw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcw
    intro i
    simp only
    rw [dig_div_pow]; exact hW _
  have hs : (((List.range 13).map fun v => (fcoef v, W / wR ^ (35 + v))).map Prod.fst).sum * 1428 < wR := by
    simpa [List.map_map, Function.comp_def] using fcoef_sum
  obtain ⟨_, hd⟩ := lin_spec wR_pos 1428 _ hb hs
  rw [hd]
  have e : (((List.range 13).map fun v => (fcoef v, W / wR ^ (35 + v))).map
      fun cw => cw.1 * dig wR cw.2 k).sum =
      ∑ v ∈ Finset.range 13, fcoef v * dig wR (W / wR ^ (35 + v)) k := by
    rw [← sum_range_map]; simp [List.map_map, Function.comp_def]
  rw [e]
  push_cast
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [dig_div_pow, show k + (35 + v) = 35 + k + v by omega]

theorem bnd_filtW (W : ℕ) : Bnd wR 1428 (filtW W) := bnd_redw (by norm_num) p_le_wR _ _

/-- `|r - 21|`. -/
def dist (r : ℕ) : ℕ := if r < 21 then 21 - r else r - 21

/-- `Int.sign (r - 21)` mod 1429. -/
def sgn (r : ℕ) : ℕ := if r < 21 then 1428 else if r = 21 then 0 else 1

theorem cheb_row_T (d : ℕ) (hd : d ≤ 211) :
    ∀ m, (dig wR (chebAt wR 1429 315 Q0 Q1 d) m : ZMod 1429) = (((QZ FT d).coeff m : ℤ) : ZMod 1429) := by
  rcases Nat.lt_or_ge d 211 with h | h
  · exact (cheb_digits FT FT_rec FT_deg Q0 Q1 bnd_Q0 bnd_Q1 digQ0_cast digQ1_cast zero_Q0 zero_Q1 d
      (by omega)).1
  · have : d = 211 := by omega
    subst this
    exact (cheb_digits FT FT_rec FT_deg Q0 Q1 bnd_Q0 bnd_Q1 digQ0_cast digQ1_cast zero_Q0 zero_Q1 210
      (by omega)).2

theorem cheb_row_U (d : ℕ) (hd : d ≤ 210) :
    ∀ m, (dig wR (chebAt wR 1429 315 Q0 E1 d) m : ZMod 1429) = (((QZ FU d).coeff m : ℤ) : ZMod 1429) := by
  have h0 : ∀ m, (dig wR Q0 m : ZMod 1429) = (((QZ FU 0).coeff m : ℤ) : ZMod 1429) := by
    intro m; rw [QZ_FU_zero]; exact digQ0_cast m
  exact (cheb_digits FU FU_rec FU_deg Q0 E1 bnd_Q0 bnd_E1 h0 digE1_cast zero_Q0 zero_E1 d
    (by omega)).1

theorem dist_le (r : ℕ) (hr : r < 233) : dist r ≤ 211 := by unfold dist; split_ifs <;> omega

theorem rowP_eq (r : ℕ) : CatalanMeasure.Parametric.rowP g239 1 r = QZ FT (dist r) := by
  unfold CatalanMeasure.Parametric.rowP QZ FT
  have h1 : Parameters.h g239 1 = 15 := rfl
  have h2 : Parameters.C g239 1 = 300 := rfl
  have h3 : rowDistance g239 1 r = dist r := by
    unfold rowDistance rowOffset dist
    have : Parameters.g g239 1 = 21 := rfl
    rw [this]
    split_ifs <;> omega
  rw [h1, h2, h3]

theorem rowD_eq (r : ℕ) (hr : r ≠ 21) :
    CatalanMeasure.Parametric.rowD g239 1 r =
      Polynomial.C (Int.sign ((r : ℤ) - 21)) * QZ FU (dist r - 1) := by
  unfold CatalanMeasure.Parametric.rowD QZ FU
  have h1 : Parameters.h g239 1 = 15 := rfl
  have h2 : Parameters.C g239 1 = 300 := rfl
  have h3 : rowDistance g239 1 r = dist r := by
    unfold rowDistance rowOffset dist
    have : Parameters.g g239 1 = 21 := rfl
    rw [this]
    split_ifs <;> omega
  have h4 : rowOffset g239 1 r = (r : ℤ) - 21 := by
    unfold rowOffset
    have : Parameters.g g239 1 = 21 := rfl
    rw [this]; rfl
  have h5 : ((dist r : ℕ) : ℤ) - 1 = ((dist r - 1 : ℕ) : ℤ) := by
    have : 1 ≤ dist r := by unfold dist; split_ifs <;> omega
    omega
  rw [h1, h2, h3, h4, h5]
  ring

theorem sgn_cast (r : ℕ) : (sgn r : ZMod 1429) = ((Int.sign ((r : ℤ) - 21) : ℤ) : ZMod 1429) := by
  unfold sgn
  split_ifs with h1 h2
  · have : Int.sign ((r : ℤ) - 21) = -1 := by
      apply Int.sign_eq_neg_one_of_neg; omega
    rw [this]
    have : ((1428 : ℕ) : ZMod 1429) = -1 := by decide
    rw [this]; simp
  · have : Int.sign ((r : ℤ) - 21) = 0 := by rw [h2]; simp
    rw [this]; simp
  · have : Int.sign ((r : ℤ) - 21) = 1 := by
      apply Int.sign_eq_one_of_pos; omega
    rw [this]; simp

theorem sgn_le (r : ℕ) : sgn r ≤ 1428 := by unfold sgn; split_ifs <;> omega

theorem decode_mem_le (n W : ℕ) (hW : Bnd wR 1428 W) : ∀ c ∈ decode wR n W, c ≤ 1428 := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hl : i < n := by simpa [decode_length] using hi
  have := decode_getD wR n W i hl
  rw [List.getD_eq_getElem _ _ hi] at this
  rw [this]; exact hW i

end CatalanCore.GNV.Witness
