module

public import CatalanCore.GNV.Witness.TablesScalar
public import CatalanMeasure.Parametric.Polynomial
public import CatalanCore.GNV.GFamily
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev rows of `rowP` / `rowD` as packed words (shared stage A)

`rowP g239 1 r = (1 - X)^15 * reversedRow 300 (T_d)` and
`rowD g239 1 r = sign * (1 - X)^15 * reversedRow 300 (U_{d-1})` with `d = |r - 21|`.
With `Q_d = (1 - X)^15 * reversedRow 300 F_d` the Chebyshev recurrence becomes
`Q_{d+2}(m) = 2 Q_{d+1}(m+1) - Q_d(m)`; every `Q_d` is one packed word.
-/

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Polynomial OAI.InternalCatalan CatalanMeasure.Parametric

namespace CatalanCore.GNV.Witness

/-! ### Polynomial level -/

theorem rev_coeff_rec (C : ℕ) (hC : 1 ≤ C) (F0 F1 F2 : ℤ[X]) (h : F2 = 2 * X * F1 - F0) (m : ℕ) :
    (reversedRow C F2).coeff m =
      2 * (reversedRow C F1).coeff (m + 1) - (reversedRow C F0).coeff m := by
  have h2 : F2 = X * (Polynomial.C (2 : ℤ) * F1) - F0 := by
    have hc : (Polynomial.C (2 : ℤ) : ℤ[X]) = 2 := by simp
    rw [h, hc]; ring
  have hk : ∀ k, F2.coeff (k + 1) = 2 * F1.coeff k - F0.coeff (k + 1) := fun k => by
    rw [h2, coeff_sub, coeff_X_mul, coeff_C_mul]
  have hk0 : F2.coeff 0 = - F0.coeff 0 := by
    rw [h2, coeff_sub, coeff_X_mul_zero]; ring
  rw [reversedRow_coeff, reversedRow_coeff, reversedRow_coeff]
  by_cases hm : m + 1 < C
  · have hm0 : m < C := by omega
    have e1 : C - 1 - m = (C - 1 - (m + 1)) + 1 := by omega
    rw [if_pos hm0, if_pos hm, if_pos hm0, e1, hk]
    try ring
  · by_cases hm2 : m < C
    · have e1 : C - 1 - m = 0 := by omega
      rw [if_pos hm2, if_neg hm, if_pos hm2, e1, hk0]
      ring
    · rw [if_neg hm2, if_neg hm, if_neg hm2]
      ring

theorem rev_poly_rec (C : ℕ) (hC : 1 ≤ C) (F0 F1 F2 : ℤ[X]) (h : F2 = 2 * X * F1 - F0)
    (hF1 : F1.coeff (C - 1) = 0) :
    X * reversedRow C F2 + X * reversedRow C F0 = Polynomial.C (2 : ℤ) * reversedRow C F1 := by
  ext m
  cases m with
  | zero =>
    rw [coeff_add, coeff_X_mul_zero, coeff_X_mul_zero, coeff_C_mul, reversedRow_coeff,
      if_pos (show 0 < C by omega)]
    simp [hF1]
  | succ m =>
    rw [coeff_add, coeff_X_mul, coeff_X_mul, coeff_C_mul, rev_coeff_rec C hC F0 F1 F2 h m]
    ring

/-- `Q_n = (1 - X)^15 * reversedRow 300 (F n)`. -/
noncomputable def QZ (F : ℕ → ℤ[X]) (n : ℕ) : ℤ[X] := (1 - X) ^ 15 * reversedRow 300 (F n)

theorem QZ_rec (F : ℕ → ℤ[X]) (hF : ∀ n, F (n + 2) = 2 * X * F (n + 1) - F n)
    (hdeg : ∀ n, (F n).natDegree ≤ n) (n : ℕ) (hn : n + 1 < 299) (m : ℕ) :
    (QZ F (n + 2)).coeff m + (QZ F n).coeff m = 2 * (QZ F (n + 1)).coeff (m + 1) := by
  have hF1 : (F (n + 1)).coeff (300 - 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg _) (by omega))
  have h := rev_poly_rec 300 (by norm_num) (F n) (F (n + 1)) (F (n + 2)) (hF n) hF1
  have h' : X * QZ F (n + 2) + X * QZ F n = Polynomial.C (2 : ℤ) * QZ F (n + 1) := by
    unfold QZ
    linear_combination ((1 - X : ℤ[X]) ^ 15) * h
  have := congrArg (fun f => f.coeff (m + 1)) h'
  simp only [coeff_add, coeff_X_mul, coeff_C_mul] at this
  exact this

theorem QZ_natDegree (F : ℕ → ℤ[X]) (n : ℕ) : (QZ F n).natDegree ≤ 314 := by
  unfold QZ
  refine (natDegree_mul_le).trans ?_
  have h1 : ((1 - X : ℤ[X]) ^ 15).natDegree ≤ 15 := by
    refine (natDegree_pow_le).trans ?_
    have : (1 - X : ℤ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp
    omega
  have h2 := reversedRow_natDegree_le 300 (F n)
  omega

theorem QZ_coeff_ge (F : ℕ → ℤ[X]) (n m : ℕ) (hm : 315 ≤ m) : (QZ F n).coeff m = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (QZ_natDegree F n) (by omega))

/-! ### Chebyshev sequences -/

noncomputable def FT (n : ℕ) : ℤ[X] := Polynomial.Chebyshev.T ℤ (n : ℤ)
noncomputable def FU (n : ℕ) : ℤ[X] := Polynomial.Chebyshev.U ℤ (n : ℤ)

theorem FT_rec (n : ℕ) : FT (n + 2) = 2 * X * FT (n + 1) - FT n := by
  unfold FT
  have := Polynomial.Chebyshev.T_add_two ℤ (n : ℤ)
  push_cast
  exact this

theorem FU_rec (n : ℕ) : FU (n + 2) = 2 * X * FU (n + 1) - FU n := by
  unfold FU
  have := Polynomial.Chebyshev.U_add_two ℤ (n : ℤ)
  push_cast
  exact this

theorem FT_deg (n : ℕ) : (FT n).natDegree ≤ n := by
  unfold FT
  rw [Polynomial.Chebyshev.natDegree_T]
  simp

theorem FU_deg (n : ℕ) : (FU n).natDegree ≤ n := by
  unfold FU
  exact (Polynomial.Chebyshev.natDegree_U_natCast ℤ n).le

theorem FT_zero : FT 0 = 1 := by simp [FT]
theorem FT_one : FT 1 = X := by simp [FT]
theorem FU_zero : FU 0 = 1 := by simp [FU]
theorem FU_one : FU 1 = 2 * X := by simp [FU]

/-! ### The initial rows -/

/-- `(-1)^u C(15, u)` mod `1429`, as a natural number. -/
def bcoef (u : ℕ) : ℕ :=
  if u % 2 = 0 then Nat.choose 15 u % 1429 else (1429 - Nat.choose 15 u % 1429) % 1429

def binL : List ℕ := (List.range 16).map bcoef
def binW : ℕ := pack wR binL

theorem bcoef_lt (u : ℕ) : bcoef u < 1429 := by
  unfold bcoef
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · exact Nat.mod_lt _ (by norm_num)

theorem bcoef_cast (u : ℕ) : (bcoef u : ZMod 1429) = (-1) ^ u * (Nat.choose 15 u : ZMod 1429) := by
  unfold bcoef
  have hlt := Nat.mod_lt (Nat.choose 15 u) (by norm_num : 0 < 1429)
  split_ifs with h
  · rw [ZMod.natCast_mod]
    have : (-1 : ZMod 1429) ^ u = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
      rw [hk, pow_mul]; simp
    rw [this, one_mul]
  · rw [ZMod.natCast_mod, Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_mod]
    have : (-1 : ZMod 1429) ^ u = -1 := by
      obtain ⟨k, hk⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
      rw [hk, pow_succ, pow_mul]; simp
    rw [this]; ring

theorem binP_coeff (u : ℕ) :
    (((1 - X : ℤ[X]) ^ 15).coeff u : ℤ) = (-1) ^ u * (Nat.choose 15 u : ℤ) := by
  have h : (1 - X : ℤ[X]) ^ 15 = - (X + Polynomial.C (-1 : ℤ)) ^ 15 := by
    have : (1 - X : ℤ[X]) = -(X + Polynomial.C (-1 : ℤ)) := by rw [C_neg, C_1]; ring
    rw [this]; exact Odd.neg_pow ⟨7, by norm_num⟩ _
  rw [h, coeff_neg, coeff_X_add_C_pow]
  by_cases hu : u ≤ 15
  · have hsq : ((-1 : ℤ) ^ u) * (-1) ^ u = 1 := by rw [← mul_pow]; simp
    have e : (-1 : ℤ) ^ (15 - u) * (-1) ^ u = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hu]; norm_num
    have h3 : (-1 : ℤ) ^ (15 - u) = - (-1) ^ u := by
      calc (-1 : ℤ) ^ (15 - u) = (-1) ^ (15 - u) * ((-1) ^ u * (-1) ^ u) := by rw [hsq, mul_one]
        _ = ((-1) ^ (15 - u) * (-1) ^ u) * (-1) ^ u := by ring
        _ = - (-1) ^ u := by rw [e]; ring
    rw [h3]; ring
  · have : Nat.choose 15 u = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]; simp

theorem dig_pow_mul (R : ℕ) (hR : 0 < R) (s w i : ℕ) :
    dig R (R ^ s * w) i = if s ≤ i then dig R w (i - s) else 0 := by
  induction s generalizing i with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc]
    cases i with
    | zero => rw [dig_shift_zero]; simp
    | succ i =>
      rw [dig_shift_succ hR, ih]
      by_cases h : s ≤ i
      · rw [if_pos h, if_pos (show s + 1 ≤ i + 1 by omega)]; congr 1; omega
      · rw [if_neg h, if_neg (by omega)]

theorem dig_binW (u : ℕ) : dig wR binW u = if u < 16 then bcoef u else 0 := by
  unfold binW binL
  have hR : 0 < wR := by unfold wR; norm_num
  rw [dig_pack hR _ (fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact lt_of_lt_of_le (bcoef_lt y) (by unfold wR; norm_num))]
  by_cases hu : u < 16
  · rw [if_pos hu, List.getD_eq_getElem _ _ (by simpa using hu)]
    simp
  · rw [if_neg hu, List.getD_eq_default _ _ (by simpa using (by omega : 16 ≤ u))]

def Q0 : ℕ := wR ^ 299 * binW
def Q1 : ℕ := wR ^ 298 * binW
/-- The word of `U_1 = 2X` rows: twice `Q1`, reduced. -/
def E1 : ℕ := redw wR 1429 315 (2 * Q1)

theorem dig_Q0 (m : ℕ) : dig wR Q0 m = if 299 ≤ m then (if m - 299 < 16 then bcoef (m - 299) else 0) else 0 := by
  have hR : 0 < wR := by unfold wR; norm_num
  unfold Q0
  rw [dig_pow_mul wR hR, dig_binW]

theorem dig_Q1 (m : ℕ) : dig wR Q1 m = if 298 ≤ m then (if m - 298 < 16 then bcoef (m - 298) else 0) else 0 := by
  have hR : 0 < wR := by unfold wR; norm_num
  unfold Q1
  rw [dig_pow_mul wR hR, dig_binW]

theorem bnd_binW : Bnd wR 1428 binW := by
  intro u
  rw [dig_binW]
  split_ifs
  · have := bcoef_lt u; omega
  · omega

theorem bnd_Q0 : Bnd wR 1428 Q0 := by
  intro m; rw [dig_Q0]; split_ifs <;> first | omega | (have := bcoef_lt (m - 299); omega)

theorem bnd_Q1 : Bnd wR 1428 Q1 := by
  intro m; rw [dig_Q1]; split_ifs <;> first | omega | (have := bcoef_lt (m - 298); omega)

theorem zero_Q0 (m : ℕ) (hm : 315 ≤ m) : dig wR Q0 m = 0 := by
  rw [dig_Q0]; split_ifs <;> omega

theorem zero_Q1 (m : ℕ) (hm : 315 ≤ m) : dig wR Q1 m = 0 := by
  rw [dig_Q1]; split_ifs <;> omega

theorem QZ_FT_zero (m : ℕ) : (QZ FT 0).coeff m = if 299 ≤ m then (-1) ^ (m - 299) * (Nat.choose 15 (m - 299) : ℤ) else 0 := by
  have hrev : reversedRow 300 (FT 0) = X ^ 299 := by
    ext i
    rw [reversedRow_coeff, FT_zero, coeff_one, coeff_X_pow]
    split_ifs <;> omega
  unfold QZ
  rw [hrev, coeff_mul_X_pow']
  by_cases h : 299 ≤ m
  · rw [if_pos h, if_pos h, binP_coeff]
  · rw [if_neg h, if_neg h]

theorem QZ_FT_one (m : ℕ) : (QZ FT 1).coeff m = if 298 ≤ m then (-1) ^ (m - 298) * (Nat.choose 15 (m - 298) : ℤ) else 0 := by
  have hrev : reversedRow 300 (FT 1) = X ^ 298 := by
    ext i
    rw [reversedRow_coeff, FT_one, coeff_X, coeff_X_pow]
    split_ifs <;> omega
  unfold QZ
  rw [hrev, coeff_mul_X_pow']
  by_cases h : 298 ≤ m
  · rw [if_pos h, if_pos h, binP_coeff]
  · rw [if_neg h, if_neg h]

theorem QZ_FU_zero : QZ FU 0 = QZ FT 0 := by
  unfold QZ; rw [FU_zero, FT_zero]

theorem QZ_FU_one (m : ℕ) : (QZ FU 1).coeff m = 2 * (QZ FT 1).coeff m := by
  unfold QZ
  rw [FU_one, FT_one]
  have : reversedRow 300 (2 * X : ℤ[X]) = Polynomial.C (2 : ℤ) * reversedRow 300 X := by
    ext i
    rw [reversedRow_coeff, coeff_C_mul, reversedRow_coeff]
    have h2X : (2 * X : ℤ[X]) = Polynomial.C 2 * X := by simp
    split_ifs
    · rw [h2X, coeff_C_mul]
    · simp
  rw [this]
  have e : (1 - X : ℤ[X]) ^ 15 * (Polynomial.C (2 : ℤ) * reversedRow 300 X) =
      Polynomial.C 2 * ((1 - X) ^ 15 * reversedRow 300 X) := by ring
  rw [e, coeff_C_mul]

/-! ### Digits of the Chebyshev chain agree with the polynomial coefficients -/

theorem cast_comb (x y : ℕ) :
    ((2 * x + (1429 - 1) * y : ℕ) : ZMod 1429) = 2 * (x : ZMod 1429) - (y : ZMod 1429) := by
  have h0 : ((1429 : ℕ) : ZMod 1429) = 0 := ZMod.natCast_self 1429
  have h1 : ((1429 - 1 : ℕ) : ZMod 1429) = -1 := by
    rw [Nat.cast_sub (by norm_num), h0]; simp
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h1]
  push_cast
  ring

theorem cheb_digits (F : ℕ → ℤ[X]) (hF : ∀ n, F (n + 2) = 2 * X * F (n + 1) - F n)
    (hdeg : ∀ n, (F n).natDegree ≤ n) (Qa Qb : ℕ)
    (hQa : Bnd wR 1428 Qa) (hQb : Bnd wR 1428 Qb)
    (h0 : ∀ m, (dig wR Qa m : ZMod 1429) = (((QZ F 0).coeff m : ℤ) : ZMod 1429))
    (h1 : ∀ m, (dig wR Qb m : ZMod 1429) = (((QZ F 1).coeff m : ℤ) : ZMod 1429))
    (hz0 : ∀ m, 315 ≤ m → dig wR Qa m = 0) (hz1 : ∀ m, 315 ≤ m → dig wR Qb m = 0) :
    ∀ d, d + 1 ≤ 211 →
      (∀ m, (dig wR (chebAt wR 1429 315 Qa Qb d) m : ZMod 1429) = (((QZ F d).coeff m : ℤ) : ZMod 1429)) ∧
      (∀ m, (dig wR (chebAt wR 1429 315 Qa Qb (d + 1)) m : ZMod 1429) =
        (((QZ F (d + 1)).coeff m : ℤ) : ZMod 1429)) := by
  have hR : 0 < wR := by unfold wR; norm_num
  have hcar : 2 * (1429 - 1) + (1429 - 1) * (1429 - 1) < wR := by unfold wR; norm_num
  intro d
  induction d with
  | zero => intro _; exact ⟨h0, h1⟩
  | succ d ih =>
    intro hd
    obtain ⟨ihA, ihB⟩ := ih (by omega)
    refine ⟨ihB, fun m => ?_⟩
    obtain ⟨hb1, hb2⟩ := chebAt_bnd (n := 315) (Q0 := Qa) (Q1 := Qb) (by norm_num) (by unfold wR; norm_num)
      hcar hQa hQb d
    obtain ⟨s1, s2, _⟩ := chebStep_dig (n := 315) (R := wR) (p := 1429) (by norm_num)
      (by unfold wR; norm_num) hb1 hb2 hcar
    have e : chebAt wR 1429 315 Qa Qb (d + 1 + 1) =
        chebStep wR 1429 315 (chebAt wR 1429 315 Qa Qb d) (chebAt wR 1429 315 Qa Qb (d + 1)) := rfl
    rw [e]
    by_cases hm : m < 315
    · have hrec := QZ_rec F hF hdeg d (by omega) m
      have hthis : (((QZ F (d + 2)).coeff m : ℤ) : ZMod 1429) =
          2 * (((QZ F (d + 1)).coeff (m + 1) : ℤ) : ZMod 1429) - (((QZ F d).coeff m : ℤ) : ZMod 1429) := by
        have := congrArg (fun z : ℤ => (z : ZMod 1429)) hrec
        simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at this
        linear_combination this
      rw [s1 m hm, ZMod.natCast_mod, cast_comb, ihB (m + 1), ihA m,
        show d + 1 + 1 = d + 2 from rfl, hthis]
    · rw [s2 m (by omega), QZ_coeff_ge F _ m (by omega)]
      simp


theorem digQ0_cast (m : ℕ) :
    (dig wR Q0 m : ZMod 1429) = (((QZ FT 0).coeff m : ℤ) : ZMod 1429) := by
  rw [dig_Q0, QZ_FT_zero]
  by_cases h : 299 ≤ m
  · by_cases h2 : m - 299 < 16
    · rw [if_pos h, if_pos h2, if_pos h, bcoef_cast]; push_cast; try rfl
    · have : Nat.choose 15 (m - 299) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [if_pos h, if_neg h2, if_pos h, this]; simp
  · rw [if_neg h, if_neg h]; simp

theorem digQ1_cast (m : ℕ) :
    (dig wR Q1 m : ZMod 1429) = (((QZ FT 1).coeff m : ℤ) : ZMod 1429) := by
  rw [dig_Q1, QZ_FT_one]
  by_cases h : 298 ≤ m
  · by_cases h2 : m - 298 < 16
    · rw [if_pos h, if_pos h2, if_pos h, bcoef_cast]; push_cast; try rfl
    · have : Nat.choose 15 (m - 298) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [if_pos h, if_neg h2, if_pos h, this]; simp
  · rw [if_neg h, if_neg h]; simp

theorem dig_E1 (m : ℕ) : dig wR E1 m = if m < 315 then 2 * dig wR Q1 m % 1429 else 0 := by
  have hR : 0 < wR := by unfold wR; norm_num
  unfold E1
  rw [dig_redw (by norm_num) (by unfold wR; norm_num)]
  have h2 : 2 * 1428 < wR := by unfold wR; norm_num
  rw [dig_mul hR bnd_Q1 h2]

theorem bnd_E1 : Bnd wR 1428 E1 := bnd_redw (by norm_num) (by unfold wR; norm_num) _ _

theorem zero_E1 (m : ℕ) (hm : 315 ≤ m) : dig wR E1 m = 0 := by
  rw [dig_E1, if_neg (by omega)]

theorem digE1_cast (m : ℕ) :
    (dig wR E1 m : ZMod 1429) = (((QZ FU 1).coeff m : ℤ) : ZMod 1429) := by
  rw [QZ_FU_one, dig_E1]
  by_cases hm : m < 315
  · rw [if_pos hm, ZMod.natCast_mod, Nat.cast_mul, digQ1_cast]; push_cast; simp
  · rw [if_neg hm, QZ_coeff_ge FT 1 m (by omega)]; simp

end CatalanCore.GNV.Witness
