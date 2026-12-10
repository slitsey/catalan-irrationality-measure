module

public import CatalanCore.Uniform.Content.Generic.Eval.Iv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Enclosure of `log x` for an enclosed `x`

`x` is enclosed at scale `S`; with `ℓ = log₂ I.lo` and `m = x S / 2^ℓ ∈ [1, 2.1]`,
`log x = log m + (ℓ - 48) log 2`, `log m = 2 Σ_{j<20} t^(2j+1)/(2j+1) + (tail ≤ 2^-48)`,
`t = (m-1)/(m+1) ≤ 0.355`; `log 2` comes from the same series at `t = 1/3`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CatalanCore.Uniform.Content.Generic.Eval
open Real

theorem atanh_sum (t : ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range (2 * M), (t ^ (i + 1) / (i + 1) - (-t) ^ (i + 1) / (i + 1)) =
      ∑ j ∈ Finset.range M, 2 * t ^ (2 * j + 1) / (2 * j + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (n := M), ih]
    have e1 : (-t) ^ (2 * M + 1 + 1) = t ^ (2 * M + 1 + 1) := by
      rw [show 2 * M + 1 + 1 = 2 * (M + 1) by ring, pow_mul, pow_mul]; simp
    have e2 : (-t) ^ (2 * M + 1) = -(t ^ (2 * M + 1)) := by
      rw [Odd.neg_pow (by exact ⟨M, rfl⟩)]
    rw [e1, e2]
    push_cast
    ring

/-- `|log((1+t)/(1-t)) - Σ_{j<M} 2 t^(2j+1)/(2j+1)| ≤ 2 t^(2M+1)/(1-t)`, `0 ≤ t < 1`. -/
theorem atanh_series (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (M : ℕ) :
    |Real.log ((1 + t) / (1 - t)) - ∑ j ∈ Finset.range M, 2 * t ^ (2 * j + 1) / (2 * j + 1)| ≤
      2 * (t ^ (2 * M + 1) / (1 - t)) := by
  have hA := Real.abs_log_sub_add_sum_range_le (x := t) (by rw [abs_of_nonneg ht0]; exact ht1) (2 * M)
  have hB := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1) (2 * M)
  rw [abs_neg, abs_of_nonneg ht0] at hB
  rw [abs_of_nonneg ht0] at hA
  have hsum := atanh_sum t M
  rw [Finset.sum_sub_distrib] at hsum
  have hlog : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  have hl2 : Real.log (1 - -t) = Real.log (1 + t) := by ring_nf
  rw [hl2] at hB
  obtain ⟨a1, a2⟩ := abs_le.1 hA
  obtain ⟨b1, b2⟩ := abs_le.1 hB
  rw [← hsum, hlog, abs_le]
  constructor <;> linarith

/-! ### Intervals -/

def oneOver (n : ℕ) : Iv := (⟨(S : ℤ), (S : ℤ)⟩ : Iv).divN n

theorem enc_oneOver {n : ℕ} (hn : 0 < n) : Enc (oneOver n) (1 / (n : ℝ)) := by
  have h : Enc ⟨(S : ℤ), (S : ℤ)⟩ (1 : ℝ) := by
    constructor <;> simp
  simpa [oneOver, one_div] using enc_divN h hn

/-- `Σ_{j<k} u^j / (2(i+j)+1)` by Horner. -/
def hor (u : Iv) : ℕ → ℕ → Iv
  | 0, _ => ⟨0, 0⟩
  | k + 1, i => (oneOver (2 * i + 1)).add ((hor u k (i + 1)).mulDivN u 1)

theorem hor_lo_nonneg (u : Iv) (hu : 0 ≤ u.lo) : ∀ k i, 0 ≤ (hor u k i).lo := by
  intro k
  induction k with
  | zero => intro i; simp [hor]
  | succ k ih =>
    intro i
    simp only [hor, Iv.add, oneOver, Iv.divN, Iv.mulDivN, Iv.mulRaw, fdiv, Iv.mulRaw]
    have h1 : 0 ≤ (S : ℤ) / ((2 * i + 1 : ℕ) : ℤ) := Int.ediv_nonneg (by exact_mod_cast S_pos.le) (by positivity)
    have h2 := ih (i + 1)
    have h3 : 0 ≤ (if 0 ≤ (hor u k (i + 1)).lo then (hor u k (i + 1)).lo * u.lo
        else (hor u k (i + 1)).lo * u.hi) := by
      simp only [h2, if_true]; exact mul_nonneg h2 hu
    have h4 : 0 ≤ (if 0 ≤ (hor u k (i + 1)).lo then (hor u k (i + 1)).lo * u.lo
        else (hor u k (i + 1)).lo * u.hi) / ((S * 1 : ℕ) : ℤ) := Int.ediv_nonneg h3 (by positivity)
    omega

theorem hor_enc (u : Iv) (x : ℝ) (hu : Enc u x) (hu0 : 0 ≤ u.lo) :
    ∀ k i : ℕ, Enc (hor u k i) (∑ j ∈ Finset.range k, x ^ j / (2 * ((i : ℝ) + j) + 1)) := by
  intro k
  induction k with
  | zero => intro i; simp [hor, Enc, EncT]
  | succ k ih =>
    intro i
    have hn : 0 < 2 * i + 1 := by omega
    have h1 := enc_oneOver hn
    have h2 := enc_mulDivN (ih (i + 1)) hu hu0 (d := 1) one_pos
    have h3 := enc_add h1 h2
    have e : (∑ j ∈ Finset.range (k + 1), x ^ j / (2 * ((i : ℝ) + j) + 1)) =
        1 / ((2 * i + 1 : ℕ) : ℝ) +
          (∑ j ∈ Finset.range k, x ^ j / (2 * (((i + 1 : ℕ) : ℝ) + j) + 1)) * x / ((1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      have h : ∀ j : ℕ, x ^ (j + 1) / (2 * ((i : ℝ) + ((j + 1 : ℕ) : ℝ)) + 1) =
          x ^ j / (2 * (((i + 1 : ℕ) : ℝ) + j) + 1) * x := by
        intro j; push_cast; rw [pow_succ]; ring
      simp only [h, ← Finset.sum_mul]
      push_cast
      simp
      ring
    rw [e]
    exact h3

/-! ### log of a mantissa in `[1, 2.2]` -/

def mulZ (I : Iv) (c : ℤ) : Iv :=
  if 0 ≤ c then ⟨I.lo * c, I.hi * c⟩ else ⟨I.hi * c, I.lo * c⟩

theorem enc_mulZ {I : Iv} {x : ℝ} (h : Enc I x) (c : ℤ) : Enc (mulZ I c) (x * c) := by
  obtain ⟨h1, h2⟩ := h
  unfold mulZ
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    constructor <;> push_cast <;> nlinarith
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hc).le
    constructor <;> push_cast <;> nlinarith

/-- `(x-1)/(x+1)` from enclosures of `x - 1` and `x + 1`. -/
def divPos (N D : Iv) : Iv := ⟨fdiv (N.lo * S) D.hi.toNat, cdiv (N.hi * S) D.lo.toNat⟩

theorem enc_divPos {N D : Iv} {a b : ℝ} (hN : Enc N a) (hD : Enc D b) (hN0 : 0 ≤ N.lo)
    (hD0 : 0 < D.lo) : Enc (divPos N D) (a / b) := by
  obtain ⟨n1, n2⟩ := hN
  obtain ⟨d1, d2⟩ := hD
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hN0' : (0 : ℝ) ≤ N.lo := by exact_mod_cast hN0
  have hD0' : (0 : ℝ) < D.lo := by exact_mod_cast hD0
  have hb : 0 < b * S := lt_of_lt_of_le hD0' d1
  have hb0 : 0 < b := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have ha : 0 ≤ a * S := le_trans hN0' n1
  have hDhi : 0 < D.hi.toNat := by
    have : (0 : ℤ) < D.hi := by
      have : (D.lo : ℝ) ≤ D.hi := le_trans d1 d2
      have : D.lo ≤ D.hi := by exact_mod_cast this
      omega
    omega
  have hDlo : 0 < D.lo.toNat := by omega
  have e : a / b * S = (a * S) * S / (b * S) := by field_simp
  have cDhi : ((D.hi.toNat : ℕ) : ℝ) = (D.hi : ℝ) := by
    have : (0 : ℤ) ≤ D.hi := by omega
    exact_mod_cast Int.toNat_of_nonneg this
  have cDlo : ((D.lo.toNat : ℕ) : ℝ) = (D.lo : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hD0.le
  have hDhiR : (0 : ℝ) < D.hi := by exact_mod_cast (show (0:ℤ) < D.hi by omega)
  have lo1 : ((fdiv (N.lo * S) D.hi.toNat : ℤ) : ℝ) ≤ (N.lo : ℝ) * S / D.hi := by
    have := fdiv_le_div hDhi (a := N.lo * (S : ℤ)) (y := (N.lo : ℝ) * S) (by push_cast; exact le_rfl)
    rw [cDhi] at this
    exact this
  have hi1 : (N.hi : ℝ) * S / D.lo ≤ ((cdiv (N.hi * S) D.lo.toNat : ℤ) : ℝ) := by
    have := div_le_cdiv hDlo (a := N.hi * (S : ℤ)) (y := (N.hi : ℝ) * S) (by push_cast; exact le_rfl)
    rw [cDlo] at this
    exact this
  have hNhi : (0 : ℝ) ≤ N.hi := le_trans ha n2
  constructor
  · refine le_trans lo1 ?_
    rw [e]
    calc (N.lo : ℝ) * S / D.hi ≤ (N.lo : ℝ) * S / (b * S) :=
          div_le_div_of_nonneg_left (by positivity) hb d2
      _ ≤ (a * S) * S / (b * S) := by
          apply div_le_div_of_nonneg_right _ hb.le
          nlinarith
  · refine le_trans ?_ hi1
    rw [e]
    calc (a * S) * S / (b * S) ≤ (N.hi : ℝ) * S / (b * S) := by
          apply div_le_div_of_nonneg_right _ hb.le
          nlinarith
      _ ≤ (N.hi : ℝ) * S / D.lo :=
          div_le_div_of_nonneg_left (by positivity) hD0' d1


theorem enc_err {δ : ℝ} (h : |δ| ≤ 1 / (S : ℝ)) : Enc ⟨-1, 1⟩ δ := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · push_cast
    have : -(1 / (S : ℝ)) * S ≤ δ * S := mul_le_mul_of_nonneg_right h1 hS.le
    have e : -(1 / (S : ℝ)) * S = -1 := by field_simp
    linarith
  · push_cast
    have : δ * S ≤ 1 / (S : ℝ) * S := mul_le_mul_of_nonneg_right h2 hS.le
    have e : 1 / (S : ℝ) * S = 1 := by field_simp
    linarith

def logMant (m : Iv) : Iv :=
  let N : Iv := ⟨m.lo - S, m.hi - S⟩
  let D : Iv := ⟨m.lo + S, m.hi + S⟩
  let t := divPos N D
  let u := t.mulDivN t 1
  (((hor u 20 0).mulDivN t 1).mulN 2).add ⟨-1, 1⟩

theorem logMant_enc {m : Iv} {x : ℝ} (hm : Enc m x) (hlo : (S : ℤ) ≤ m.lo)
    (hhi : m.hi * 10 ≤ 22 * (S : ℤ)) : Enc (logMant m) (Real.log x) := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  obtain ⟨m1, m2⟩ := hm
  have hlo' : (S : ℝ) ≤ m.lo := by exact_mod_cast hlo
  have hhi' : (m.hi : ℝ) * 10 ≤ 22 * S := by exact_mod_cast hhi
  have hx1 : 1 ≤ x := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hx2 : x ≤ 2.2 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hN : Enc (⟨m.lo - S, m.hi - S⟩ : Iv) (x - 1) := by
    constructor <;> push_cast <;> nlinarith
  have hD : Enc (⟨m.lo + S, m.hi + S⟩ : Iv) (x + 1) := by
    constructor <;> push_cast <;> nlinarith
  have hN0 : 0 ≤ ((⟨m.lo - S, m.hi - S⟩ : Iv)).lo := by simp only; omega
  have hD0 : 0 < ((⟨m.lo + S, m.hi + S⟩ : Iv)).lo := by
    simp only; have := S_pos; omega
  have ht := enc_divPos hN hD hN0 hD0
  have ht0 : 0 ≤ (divPos ⟨m.lo - S, m.hi - S⟩ ⟨m.lo + S, m.hi + S⟩).lo := by
    unfold divPos fdiv
    apply Int.ediv_nonneg _ (by positivity)
    simp only
    exact mul_nonneg (by omega) (by exact_mod_cast S_pos.le)
  set t : ℝ := (x - 1) / (x + 1) with htdef
  have htn : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht2 : t ≤ 0.375 := by
    rw [htdef, div_le_iff₀ (by linarith)]; linarith
  have hu := enc_mulDivN ht ht ht0 (d := 1) one_pos
  have hu' : Enc ((divPos ⟨m.lo - S, m.hi - S⟩ ⟨m.lo + S, m.hi + S⟩).mulDivN
      (divPos ⟨m.lo - S, m.hi - S⟩ ⟨m.lo + S, m.hi + S⟩) 1) (t ^ 2) := by
    simpa [sq] using hu
  have hu0 : 0 ≤ ((divPos ⟨m.lo - S, m.hi - S⟩ ⟨m.lo + S, m.hi + S⟩).mulDivN
      (divPos ⟨m.lo - S, m.hi - S⟩ ⟨m.lo + S, m.hi + S⟩) 1).lo := by
    unfold Iv.mulDivN Iv.divN Iv.mulRaw fdiv
    apply Int.ediv_nonneg _ (by positivity)
    simp only [ht0, if_true]
    exact mul_nonneg ht0 ht0
  have hH := hor_enc _ (t ^ 2) hu' hu0 20 0
  have hmul := enc_mulDivN hH ht ht0 (d := 1) one_pos
  have h2 := enc_mulN hmul 2
  -- tail
  have hser := atanh_series t htn (by linarith) 20
  have hxt : (1 + t) / (1 - t) = x := by
    rw [htdef]; field_simp; ring
  rw [hxt] at hser
  have htail : 2 * (t ^ (2 * 20 + 1) / (1 - t)) ≤ 1 / (S : ℝ) := by
    have h1 : t ^ (2 * 20 + 1) ≤ (0.375 : ℝ) ^ (2 * 20 + 1) := pow_le_pow_left₀ htn ht2 _
    have h2' : 2 * ((0.375 : ℝ) ^ (2 * 20 + 1) / (1 - 0.375)) ≤ 1 / (S : ℝ) := by
      unfold S; norm_num
    calc 2 * (t ^ (2 * 20 + 1) / (1 - t)) ≤ 2 * ((0.375 : ℝ) ^ (2 * 20 + 1) / (1 - 0.375)) := by
          have : (1 - 0.375 : ℝ) ≤ 1 - t := by linarith
          have h0 : 0 ≤ t ^ (2 * 20 + 1) := pow_nonneg htn _
          have : t ^ (2 * 20 + 1) / (1 - t) ≤ (0.375 : ℝ) ^ (2 * 20 + 1) / (1 - 0.375) := by
            apply div_le_div₀ (by positivity) h1 (by norm_num) this
          linarith
      _ ≤ 1 / (S : ℝ) := h2'
  have herr := enc_err (le_trans hser htail)
  have := enc_add h2 herr
  unfold logMant
  convert this using 1
  have e : ∑ j ∈ Finset.range 20, 2 * t ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
      (∑ j ∈ Finset.range 20, (t ^ 2) ^ j / (2 * (((0 : ℕ) : ℝ) + j) + 1)) * t / ((1 : ℕ) : ℝ) * 2 := by
    rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← pow_mul]
    push_cast
    ring
  rw [e]
  ring

/-! ### Logarithm of an enclosed number -/

def mOf (I : Iv) : Iv :=
  ⟨fdiv (I.lo * S) (2 ^ Nat.log2 I.lo.toNat), cdiv (I.hi * S) (2 ^ Nat.log2 I.lo.toNat)⟩

def LN2 : Iv := logMant ⟨2 * (S : ℤ), 2 * (S : ℤ)⟩

theorem enc_ln2 : Enc LN2 (Real.log 2) := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have h : Enc (⟨2 * (S : ℤ), 2 * (S : ℤ)⟩ : Iv) 2 := by
    constructor <;> push_cast <;> nlinarith
  exact logMant_enc h (by have := S_pos; simp only; omega) (by have := S_pos; simp only; omega)

def logIv (I : Iv) : Iv :=
  (logMant (mOf I)).add (mulZ LN2 ((Nat.log2 I.lo.toNat : ℤ) - 48))

theorem logIv_enc {I : Iv} {s : ℝ} (hI : Enc I s) (hlo : (S : ℤ) ≤ (mOf I).lo)
    (hhi : (mOf I).hi * 10 ≤ 22 * (S : ℤ)) : Enc (logIv I) (Real.log s) := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  set l := Nat.log2 I.lo.toNat with hl
  have h2l : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) := by positivity
  have hI' : Enc (⟨I.lo * S, I.hi * S⟩ : Iv) (s * S) := by
    obtain ⟨a, b⟩ := hI
    constructor <;> push_cast
    · exact mul_le_mul_of_nonneg_right a hS.le
    · exact mul_le_mul_of_nonneg_right b hS.le
  have hm0 := enc_divN hI' (m := 2 ^ l) (by positivity)
  have hm : Enc (mOf I) (s * S / ((2 ^ l : ℕ) : ℝ)) := hm0
  have hL := logMant_enc hm hlo hhi
  have hx1 : 1 ≤ s * S / ((2 ^ l : ℕ) : ℝ) := by
    obtain ⟨m1, _⟩ := hm
    have hlo' : (S : ℝ) ≤ (mOf I).lo := by exact_mod_cast hlo
    by_contra hcon
    push Not at hcon
    nlinarith
  have hspos : 0 < s := by
    by_contra hcon
    push Not at hcon
    have : s * S / ((2 ^ l : ℕ) : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) h2l.le
    linarith
  have hlog : Real.log s = Real.log (s * S / ((2 ^ l : ℕ) : ℝ)) + Real.log 2 * (((l : ℤ) - 48 : ℤ) : ℝ) := by
    have hx0 : 0 < s * S / ((2 ^ l : ℕ) : ℝ) := by linarith
    have : s = (s * S / ((2 ^ l : ℕ) : ℝ)) * (2 : ℝ) ^ l / (2 : ℝ) ^ 48 := by
      unfold S; push_cast; field_simp; norm_num
    conv_lhs => rw [this]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hx0.ne' (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog]
  exact enc_add hL (enc_mulZ enc_ln2 ((l : ℤ) - 48))

end CatalanCore.Uniform.Content.Generic.Eval
