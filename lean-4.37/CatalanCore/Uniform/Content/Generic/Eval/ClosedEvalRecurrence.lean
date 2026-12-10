module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalLogPrecise
public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalPsi

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.Eval

private def fixedRangeSum (f : ℕ → Iv) : ℕ → Iv
  | 0 => ⟨0, 0⟩
  | n + 1 => (fixedRangeSum f n).add (f n)

private theorem fixedRangeSum_sound {T : ℕ} {f : ℕ → Iv} {g : ℕ → ℝ}
    (h : ∀ i, EncT T (f i) (g i)) (n : ℕ) :
    EncT T (fixedRangeSum f n) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simp [EncT, fixedRangeSum]
  | succ n ih =>
    rw [fixedRangeSum, Finset.sum_range_succ]
    exact enc_add ih (h n)

private theorem fixedRangeSum_width {f : ℕ → Iv} {w : ℝ}
    (h : ∀ i, (f i).tickWidth ≤ w) (n : ℕ) :
    (fixedRangeSum f n).tickWidth ≤ (n : ℝ) * w := by
  induction n with
  | zero => simp [fixedRangeSum, Iv.tickWidth]
  | succ n ih =>
    rw [fixedRangeSum, Iv.tickWidth_add, Nat.cast_succ]
    linarith only [ih, h n]

private def reciprocalTick (T den num : ℕ) (square : Bool) : Iv :=
  let a := if square then den * den else den
  let b := if square then num * num else num
  let v : ℤ := (T : ℤ) * (a : ℤ)
  (⟨v, v⟩ : Iv).divN b

private theorem reciprocalTick_sound (T den num : ℕ) (hnum : 0 < num) (square : Bool) :
    EncT T (reciprocalTick T den num square)
      (if square then ((den : ℝ) / num) ^ 2 else (den : ℝ) / num) := by
  cases square with
  | false =>
    have h : EncT T ⟨(T : ℤ) * den, (T : ℤ) * den⟩ (den : ℝ) := by
      unfold EncT
      push_cast
      rw [mul_comm (den : ℝ)]
      exact ⟨le_rfl, le_rfl⟩
    exact enc_divN h hnum
  | true =>
    have h : EncT T ⟨(T : ℤ) * (den * den : ℕ), (T : ℤ) * (den * den : ℕ)⟩
        ((den * den : ℕ) : ℝ) := by
      unfold EncT
      push_cast
      rw [mul_comm ((den : ℝ) * den)]
      exact ⟨le_rfl, le_rfl⟩
    have hh := enc_divN h (Nat.mul_pos hnum hnum)
    simp only [reciprocalTick, if_true, pow_two, div_mul_div_comm, Nat.cast_mul]
    simpa only [Nat.cast_mul] using hh

private theorem reciprocalTick_width (T den num : ℕ) (hnum : 0 < num) (square : Bool) :
    (reciprocalTick T den num square).tickWidth ≤ 2 := by
  have h : 0 < if square then num * num else num := by split <;> positivity
  simpa only [reciprocalTick, Iv.tickWidth, sub_self, zero_div, zero_add] using
    Iv.tickWidth_divN (⟨(T : ℤ) * (if square then den * den else den : ℕ),
      (T : ℤ) * (if square then den * den else den : ℕ)⟩ : Iv) h

private theorem closedRecurrenceRatio {y : ℚ} (hy : 0 < y) (j : ℕ) :
    (y : ℝ) + (j : ℝ) = ((y.num.natAbs + y.den * j : ℕ) : ℝ) / y.den := by
  have hp : 0 < y.num := Rat.num_pos.mpr hy
  have hd : (0 : ℝ) < y.den := Nat.cast_pos.mpr y.den_pos
  rw [Rat.cast_def]
  push_cast
  have hcast : (y.num.natAbs : ℝ) = (y.num : ℝ) := by
    calc
      (y.num.natAbs : ℝ) = (((y.num.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
      _ = _ := congrArg (fun a : ℤ ↦ (a : ℝ)) (Int.natAbs_of_nonneg hp.le)
  rw [hcast]
  field_simp
  <;> ring

private theorem closedRecurrenceNum_pos {y : ℚ} (hy : 0 < y) (j : ℕ) :
    0 < y.num.natAbs + y.den * j :=
  (Int.natAbs_pos.mpr (Rat.num_pos.mpr hy).ne').trans_le (Nat.le_add_right _ _)

def closedRecurrenceBits (p n : ℕ) : ℕ := p + (n + 4).log2 + 8

private def fixedReciprocalSum (T : ℕ) (y : ℚ) (square : Bool) (n : ℕ) : Iv :=
  fixedRangeSum (fun j ↦ reciprocalTick T y.den (y.num.natAbs + y.den * j) square) n

/-- Signed reciprocal or reciprocal-square recurrence from the window back to the input. -/
def closedReciprocalCorrection (p : ℕ) (y : ℚ) (n : ℕ) (square : Bool) : ClosedInterval :=
  let T := closedOddScale (closedRecurrenceBits p n)
  closedFromFixed T ((fixedReciprocalSum T y square n).add (fixedReciprocalSum T y square 3).neg)

noncomputable def reciprocalSumReal (y : ℝ) (square : Bool) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, if square then 1 / (y + (j : ℝ)) ^ 2 else 1 / (y + (j : ℝ))

private theorem fixedReciprocalSum_sound {y : ℚ} (hy : 0 < y) (T n : ℕ) (square : Bool) :
    EncT T (fixedReciprocalSum T y square n) (reciprocalSumReal (y : ℝ) square n) := by
  apply fixedRangeSum_sound
  intro j
  have hpos := closedRecurrenceNum_pos hy j
  have he : (y.den : ℝ) / ((y.num.natAbs + y.den * j : ℕ) : ℝ) =
      1 / ((y : ℝ) + (j : ℝ)) := by
    rw [closedRecurrenceRatio hy j, one_div_div]
  have huv := reciprocalTick_sound T y.den _ hpos square
  rw [he] at huv
  cases square <;> simpa [div_pow] using huv

theorem closedReciprocalCorrection_sound {y : ℚ} (hy : 0 < y) (p n : ℕ) (square : Bool) :
    (closedReciprocalCorrection p y n square).Has
      (reciprocalSumReal (y : ℝ) square n - reciprocalSumReal (y : ℝ) square 3) := by
  let T := closedOddScale (closedRecurrenceBits p n)
  exact closedFromFixed_sound (closedOddScale_pos _) (by
    simpa only [sub_eq_add_neg] using
      enc_add (fixedReciprocalSum_sound hy T n square) (enc_neg (fixedReciprocalSum_sound hy T 3 square)))

private theorem closedRecurrenceScale_budget (p n : ℕ) :
    ((n : ℝ) + 3) * (2 : ℝ) ^ (p + 7) ≤
      (closedOddScale (closedRecurrenceBits p n) : ℝ) := by
  have h := (closed_pow_log2_succ (n + 4)).le
  push_cast at h
  have h' : (n : ℝ) + 3 ≤ 2 ^ ((n + 4).log2 + 1) := by
    linarith only [h]
  have hv := closedOddScale_ge_real (closedRecurrenceBits p n)
  refine (mul_le_mul_of_nonneg_right h' (by positivity)).trans ?_
  rw [← pow_add]
  have he : (n + 4).log2 + 1 + (p + 7) = closedRecurrenceBits p n := by
    unfold closedRecurrenceBits
    omega
  rw [he]
  exact hv

theorem closedReciprocalCorrection_width {y : ℚ} (hy : 0 < y)
    (p n : ℕ) (square : Bool) :
    (closedReciprocalCorrection p y n square).width ≤ 1 / (2 : ℝ) ^ (p + 6) := by
  let T := closedOddScale (closedRecurrenceBits p n)
  have hs (s : ℕ) : (fixedReciprocalSum T y square s).tickWidth ≤ (s : ℝ) * 2 :=
    fixedRangeSum_width (fun j ↦ reciprocalTick_width T _ _ (closedRecurrenceNum_pos hy j) square) _
  have hT : (0 : ℝ) < T := by exact_mod_cast closedOddScale_pos (closedRecurrenceBits p n)
  change (closedFromFixed T ((fixedReciprocalSum T y square n).add (fixedReciprocalSum T y square 3).neg)).width ≤ _
  rw [closedFromFixed_width, Iv.tickWidth_add, Iv.tickWidth_neg]
  apply (div_le_div_iff₀ hT (by positivity)).mpr
  have hb := closedRecurrenceScale_budget p n
  rw [pow_succ] at hb
  have h := mul_le_mul_of_nonneg_right (add_le_add (hs n) (hs 3))
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p + 6))
  push_cast at h
  nlinarith only [h, hb]


private def fixedLogSum (T r : ℕ) (y : ℚ) (n : ℕ) : Iv :=
  let den := closedLogNatPrecise (r + 3) y.den
  let denTicks := closedToFixed T den
  let numTicks := fixedRangeSum
    (fun j ↦ closedToFixed T (closedLogNatPrecise (r + 3) (y.num.natAbs + y.den * j))) n
  numTicks.add (denTicks.mulN n).neg

private theorem fixedLogSum_sound {y : ℚ} (hy : 0 < y) (T r n : ℕ) :
    EncT T (fixedLogSum T r y n) (∑ j ∈ Finset.range n, Real.log ((y : ℝ) + (j : ℝ))) := by
  let f := fun j : ℕ ↦ Real.log ((y.num.natAbs + y.den * j : ℕ) : ℝ)
  have hd : (0 : ℝ) < (y.den : ℝ) := Nat.cast_pos.mpr y.den_pos
  have hnum := fixedRangeSum_sound (T := T) (g := f)
    (fun j ↦ closedToFixed_sound (closedLogNatPrecise_sound (closedRecurrenceNum_pos hy j) (r + 3))) n
  have hden := closedToFixed_sound (T := T) (closedLogNatPrecise_sound y.den_pos (r + 3))
  have h := enc_add hnum (enc_neg (enc_mulN hden n))
  have he : (∑ j ∈ Finset.range n, f j) + -(Real.log (y.den : ℝ) * (n : ℝ)) =
      ∑ j ∈ Finset.range n, Real.log ((y : ℝ) + (j : ℝ)) := by
    have hlog (j : ℕ) : Real.log ((y : ℝ) + (j : ℝ)) = f j - Real.log (y.den : ℝ) := by
      rw [closedRecurrenceRatio hy j, Real.log_div
        (Nat.cast_pos.mpr (closedRecurrenceNum_pos hy j)).ne' hd.ne'] <;> rfl
    simp_rw [hlog]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [he] at h
  exact h

private theorem fixedLogSum_width {y : ℚ} (hy : 0 < y) (T r n : ℕ)
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ (r + 2)) :
    (fixedLogSum T r y n).tickWidth ≤ 6 * (n : ℝ) := by
  have hw (a : ℕ) (ha : 0 < a) :
      (closedToFixed T (closedLogNatPrecise (r + 3) a)).tickWidth ≤ 3 := by
    have hh := (closedToFixed_width_lt T (closedLogNatPrecise (r + 3) a)).le
    have ha' := mul_le_mul_of_nonneg_left (closedLogNatPrecise_width ha (r + 3)) (Nat.cast_nonneg T)
    have hx := mul_le_mul_of_nonneg_right hT
      (by positivity : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (r + 3))
    have hr : (2 : ℝ) ^ (r + 2) * (1 / (2 : ℝ) ^ (r + 3)) ≤ 1 := by
      rw [show r + 3 = (r + 2) + 1 by omega, pow_succ (2 : ℝ) (r + 2)]
      rw [show (2 : ℝ) ^ (r + 2) * (1 / ((2 : ℝ) ^ (r + 2) * 2)) = 1 / 2 by
        field_simp]
      norm_num
    linarith only [hh, ha'.trans (hx.trans hr)]
  have hnum := fixedRangeSum_width (w := 3)
    (fun j ↦ hw _ (closedRecurrenceNum_pos hy j)) n
  have hd := hw _ y.den_pos
  unfold fixedLogSum
  rw [Iv.tickWidth_add, Iv.tickWidth_neg, Iv.tickWidth_mulN]
  have hmul := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hnum, hmul]

/-- Logarithmic recurrence summed at a single finer integer scale. -/
def closedLogGammaCorrection (p : ℕ) (y : ℚ) (n : ℕ) : ClosedInterval :=
  let r := closedRecurrenceBits p n
  let T := closedOddScale r
  closedFromFixed T ((fixedLogSum T r y n).add (fixedLogSum T r y 3).neg)

theorem closedLogGammaCorrection_sound {y : ℚ} (hy : 0 < y) (p n : ℕ) :
    (closedLogGammaCorrection p y n).Has
      ((∑ j ∈ Finset.range n, Real.log ((y : ℝ) + (j : ℝ))) -
        ∑ j ∈ Finset.range 3, Real.log ((y : ℝ) + (j : ℝ))) := by
  let r := closedRecurrenceBits p n
  let T := closedOddScale r
  exact closedFromFixed_sound (closedOddScale_pos _) (by
    simpa only [sub_eq_add_neg] using
      enc_add (fixedLogSum_sound hy T r n) (enc_neg (fixedLogSum_sound hy T r 3)))

theorem closedLogGammaCorrection_width {y : ℚ} (hy : 0 < y) (p n : ℕ) :
    (closedLogGammaCorrection p y n).width ≤ 1 / (2 : ℝ) ^ (p + 4) := by
  let r := closedRecurrenceBits p n
  let T := closedOddScale r
  have hTo : (T : ℝ) ≤ (2 : ℝ) ^ (r + 2) := by
    dsimp [T, closedOddScale]
    push_cast
    rw [show r + 2 = (r + 1) + 1 by omega, pow_succ (2 : ℝ) (r + 1)]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
    linarith
  have hw (s : ℕ) := fixedLogSum_width (n := s) hy T r hTo
  have hT : (0 : ℝ) < T := by exact_mod_cast closedOddScale_pos r
  change (closedFromFixed T ((fixedLogSum T r y n).add (fixedLogSum T r y 3).neg)).width ≤ _
  rw [closedFromFixed_width, Iv.tickWidth_add, Iv.tickWidth_neg]
  apply (div_le_div_iff₀ hT (by positivity)).mpr
  have hb := closedRecurrenceScale_budget p n
  rw [show p + 7 = (p + 4) + 3 by omega, pow_add] at hb
  norm_num at hb
  have hw' := mul_le_mul_of_nonneg_right (add_le_add (hw n) (hw 3))
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p + 4))
  push_cast at hw'
  nlinarith only [hw', hb, mul_nonneg (show 0 ≤ (n : ℝ) + 3 by positivity)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p + 4))]

end CatalanCore.Uniform.Content.Generic.Eval
