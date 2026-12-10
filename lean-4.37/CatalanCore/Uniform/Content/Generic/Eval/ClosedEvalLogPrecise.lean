module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalFixedWidth

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.Eval

private def logSeed (T j : ℕ) : Iv :=
  (⟨2 * (T : ℤ), 2 * (T : ℤ)⟩ : Iv).divN (2 * j + 1)

private theorem logSeed_sound (T j : ℕ) :
    EncT T (logSeed T j) (2 / (2 * (j : ℝ) + 1)) := by
  have h : EncT T ⟨2 * (T : ℤ), 2 * (T : ℤ)⟩ 2 := by
    unfold EncT
    push_cast
    exact ⟨le_rfl, le_rfl⟩
  simpa only [logSeed, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    enc_divN h (m := 2 * j + 1) (by omega)

private theorem logSeed_width (T j : ℕ) : (logSeed T j).tickWidth ≤ 2 := by
  unfold logSeed
  simpa only [Iv.tickWidth, sub_self, zero_div, zero_add] using
    Iv.tickWidth_divN (⟨2 * (T : ℤ), 2 * (T : ℤ)⟩ : Iv) (d := 2 * j + 1) (by omega)

private def logRow (T : ℕ) : ℕ → ℕ → List Iv
  | 0, _ => []
  | d + 1, i => logSeed T i :: logRow T d (i + 1)

private noncomputable def logRealRow : ℕ → ℕ → List ℝ
  | 0, _ => []
  | d + 1, i => (2 / (2 * (i : ℝ) + 1)) :: logRealRow d (i + 1)

private theorem logRow_sound (T d i : ℕ) :
    List.Forall₂ (EncT T) (logRow T d i) (logRealRow d i) := by
  induction d generalizing i with
  | zero => exact List.Forall₂.nil
  | succ d ih => exact List.Forall₂.cons (logSeed_sound T i) (ih (i + 1))

private theorem logRow_width (T d i : ℕ) :
    ∀ a ∈ logRow T d i, a.tickWidth ≤ 2 := by
  induction d generalizing i with
  | zero => simp [logRow]
  | succ d ih =>
    intro a ha
    simp only [logRow, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact logSeed_width _ _
    · exact ih (i + 1) a ha

private theorem logRealRow_spec (x : ℝ) (d i : ℕ) :
    closedRealHorner x (logRealRow d i) =
      ∑ j ∈ Finset.range d, 2 * x ^ j / (2 * ((i : ℝ) + j) + 1) := by
  induction d generalizing i with
  | zero => simp [logRealRow, closedRealHorner]
  | succ d ih =>
    rw [logRealRow, closedRealHorner, ih, Finset.sum_range_succ', add_comm
      (2 / (2 * (i : ℝ) + 1)), Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      push_cast
      ring
    · simp

private def logReducedArgument (m : ℚ) : ℚ := (m - 1) / (m + 1)

private theorem logReducedArgument_bounds {m : ℚ} (h₁ : 1 ≤ m) (h₂ : m ≤ 2) :
    0 ≤ (logReducedArgument m : ℝ) ∧ (logReducedArgument m : ℝ) ≤ 1 / 3 := by
  have h₁' : (1 : ℝ) ≤ m := by exact_mod_cast h₁
  have h₂' : (m : ℝ) ≤ 2 := by exact_mod_cast h₂
  unfold logReducedArgument
  push_cast
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · apply (div_le_iff₀ (by linarith)).mpr
    linarith

private def logFixedMantissa (T d : ℕ) (m : ℚ) : ClosedInterval :=
  let t := logReducedArgument m
  let core := (closedFixedHorner (t ^ 2) (logRow T d 0)).mulRat t
  (closedFromFixed T core).add (ClosedInterval.symmetric 0 (1 / 9 ^ d))

private theorem logFixedMantissa_remainder {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1 / 3) (d : ℕ) :
    2 * (t ^ (2 * d + 1) / (1 - t)) ≤ 1 / (9 : ℝ) ^ d := by
  have hd : 0 < 1 - t := by linarith
  have hp := pow_le_pow_left₀ h₀ h₁ (2 * d + 1)
  calc
    _ ≤ 2 * ((1 / 3 : ℝ) ^ (2 * d + 1) / (1 - 1 / 3)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div₀ (by positivity) hp (by norm_num) (by linarith)
    _ = _ := by
      rw [pow_succ, pow_mul]
      norm_num [div_pow]
      <;> ring

private theorem logFixedMantissa_sound {T d : ℕ} (hT : 0 < T) {m : ℚ}
    (h₁ : 1 ≤ m) (h₂ : m ≤ 2) : (logFixedMantissa T d m).Has (Real.log (m : ℝ)) := by
  let t := logReducedArgument m
  obtain ⟨ht₀, ht₁⟩ := logReducedArgument_bounds h₁ h₂
  have ht : (t : ℝ) < 1 := lt_of_le_of_lt ht₁ (by norm_num)
  have hcore := closedFromFixed_sound hT
    (Iv.enc_mulRat (closedFixedHorner_sound (t ^ 2) (logRow_sound T d 0)) t)
  have hpoly : (t : ℝ) * closedRealHorner ((t ^ 2 : ℚ) : ℝ) (logRealRow d 0) =
      ∑ j ∈ Finset.range d, 2 * (t : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
    rw [logRealRow_spec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rw [← pow_mul, pow_succ]
    ring
  rw [hpoly] at hcore
  let v : ℝ := ∑ j ∈ Finset.range d, 2 * (t : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)
  have hm : (1 + (t : ℝ)) / (1 - t) = (m : ℝ) := by
    have h₁' : (1 : ℝ) ≤ m := by exact_mod_cast h₁
    dsimp [t, logReducedArgument]
    push_cast
    field_simp
    <;> ring
  have hr := atanh_series (t : ℝ) ht₀ ht d
  have hr' : |Real.log (m : ℝ) - v| ≤ 1 / (9 : ℝ) ^ d := by
    rw [hm] at hr
    have h : |Real.log (m : ℝ) - v| ≤ 2 * ((t : ℝ) ^ (2 * d + 1) / (1 - t)) := by
      simpa only [v, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hr
    exact h.trans (logFixedMantissa_remainder ht₀ ht₁ _)
  have hpad : (ClosedInterval.symmetric 0 (1 / 9 ^ d)).Has (Real.log (m : ℝ) - v) := by
    apply ClosedInterval.has_symmetric
    push_cast
    simpa only [sub_zero] using hr'
  have h := ClosedInterval.has_add hcore hpad
  change ClosedInterval.Has _ (v + (Real.log (m : ℝ) - v)) at h
  rw [show v + (Real.log (m : ℝ) - v) = Real.log (m : ℝ) by ring] at h
  exact h

private theorem logFixedMantissa_width {T d : ℕ} (hT : 0 < T) {m : ℚ}
    (h₁ : 1 ≤ m) (h₂ : m ≤ 2) :
    (logFixedMantissa T d m).width ≤ 6 / (T : ℝ) + 2 / (9 : ℝ) ^ d := by
  let t := logReducedArgument m
  obtain ⟨ht₀, ht₁⟩ := logReducedArgument_bounds h₁ h₂
  have ht : |(t : ℝ)| ≤ 1 / 3 := by rwa [abs_of_nonneg ht₀]
  have hs : |((t ^ 2 : ℚ) : ℝ)| ≤ 1 / 2 := by
    rw [Rat.cast_pow, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [mul_le_mul_of_nonneg_right ht₁ ht₀, ht₁]
  have hh := closedFixedHorner_width (t ^ 2) hs 2 (by norm_num) (logRow_width T d 0)
  have hw := (closedFixedHorner (t ^ 2) (logRow T d 0)).tickWidth_mulRat t
  have hw' : ((closedFixedHorner (t ^ 2) (logRow T d 0)).mulRat t).tickWidth ≤ 6 := by
    have h := mul_le_mul_of_nonneg_left hh (abs_nonneg (t : ℝ))
    linarith only [hw, h, ht]
  unfold logFixedMantissa
  dsimp only
  rw [ClosedInterval.width_add, ClosedInterval.width_symmetric, closedFromFixed_width]
  push_cast
  rw [show (2 : ℝ) * (1 / 9 ^ d) = 2 / 9 ^ d by ring]
  exact add_le_add (div_le_div_of_nonneg_right hw' (Nat.cast_nonneg T)) le_rfl

/-- Positive integer logarithm by binary range reduction and fixed-point atanh. -/
def closedLogNatPrecise (p n : ℕ) : ClosedInterval :=
  let e := n.log2
  let r := p + (e + 1).log2 + 8
  let T := closedOddScale r
  let d := (r + 2) / 3
  let m : ℚ := (n : ℚ) / (2 ^ e : ℕ)
  (logFixedMantissa T d m).add ((logFixedMantissa T d 2).scale e)

theorem closedLogNatPrecise_sound {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (closedLogNatPrecise p n).Has (Real.log (n : ℝ)) := by
  let e := n.log2
  let r := p + (e + 1).log2 + 8
  let m : ℚ := (n : ℚ) / (2 ^ e : ℕ)
  have hp : (0 : ℚ) < (2 ^ e : ℕ) := by positivity
  have hm₁ : 1 ≤ m := by
    dsimp [m]
    rw [le_div_iff₀ hp, one_mul]
    exact_mod_cast Nat.log2_self_le hn.ne'
  have hm₂ : m ≤ 2 := by
    dsimp [m]
    rw [div_le_iff₀ hp]
    have h : n < 2 ^ (e + 1) := by
      have h := closed_pow_log2_succ n
      exact_mod_cast h
    rw [pow_succ] at h
    exact_mod_cast (Nat.mul_comm _ _ ▸ h.le)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (zero_lt_one.trans_le hm₁)
  have hs : Real.log (n : ℝ) = Real.log (m : ℝ) + (e : ℝ) * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul hm'.ne' (by positivity)]
    congr 1
    dsimp [m]
    push_cast
    field_simp
  unfold closedLogNatPrecise
  rw [hs]
  simpa only [Rat.cast_natCast, Rat.cast_ofNat] using
    ClosedInterval.has_add
      (logFixedMantissa_sound (d := (r + 2) / 3) (closedOddScale_pos r) hm₁ hm₂)
      (ClosedInterval.has_scale
        (logFixedMantissa_sound (d := (r + 2) / 3) (closedOddScale_pos r)
          (m := 2) (by norm_num) le_rfl) (e : ℚ))


theorem closedLogNatPrecise_width {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (closedLogNatPrecise p n).width ≤ 1 / (2 : ℝ) ^ p := by
  let e := n.log2
  let r := p + (e + 1).log2 + 8
  let d := (r + 2) / 3
  let T := closedOddScale r
  let m : ℚ := (n : ℚ) / (2 ^ e : ℕ)
  have hP : (0 : ℚ) < (2 ^ e : ℕ) := by positivity
  have hm₁ : 1 ≤ m := by
    dsimp [m]
    rw [le_div_iff₀ hP, one_mul]
    exact_mod_cast Nat.log2_self_le hn.ne'
  have hm₂ : m ≤ 2 := by
    dsimp [m]
    rw [div_le_iff₀ hP]
    have h : n < 2 ^ (e + 1) := by exact_mod_cast closed_pow_log2_succ n
    rw [pow_succ, Nat.mul_comm] at h
    exact_mod_cast h.le
  have hd : r ≤ 3 * d := by dsimp [d]; omega
  have hpow : (2 : ℝ) ^ r ≤ (9 : ℝ) ^ d := by
    calc
      _ ≤ (2 : ℝ) ^ (3 * d) := pow_le_pow_right₀ (by norm_num) hd
      _ = (8 : ℝ) ^ d := by rw [pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hT : 0 < T := closedOddScale_pos r
  have hgrid : (2 : ℝ) ^ r ≤ T := closedOddScale_ge_real r
  have hmant : 6 / (T : ℝ) + 2 / (9 : ℝ) ^ d ≤ 8 / (2 : ℝ) ^ r := by
    have ha := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by positivity) hgrid
    have hb := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hpow
    exact (add_le_add ha hb).trans_eq (by ring)
  have ha := (logFixedMantissa_width (d := d) hT hm₁ hm₂).trans hmant
  have hb := (logFixedMantissa_width (d := d) hT (m := 2) (by norm_num) le_rfl).trans hmant
  change ((logFixedMantissa T d m).add ((logFixedMantissa T d 2).scale e)).width ≤ _
  rw [ClosedInterval.width_add, ClosedInterval.width_scale, Rat.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg e)]
  have hsum := add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) e))
  refine hsum.trans ?_
  have he : (e : ℝ) + 1 ≤ 2 ^ ((e + 1).log2 + 1) := by
    have h := (closed_pow_log2_succ (e + 1)).le
    push_cast at h
    exact h
  have hg : (8 * ((e : ℝ) + 1)) * (2 : ℝ) ^ p ≤ (2 : ℝ) ^ r := by
    dsimp [r]
    rw [pow_succ] at he
    rw [pow_add, pow_add]
    norm_num at he ⊢
    have h := mul_le_mul_of_nonneg_right he (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
    nlinarith only [h, mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((e + 1).log2))]
  rw [show 8 / (2 : ℝ) ^ r + (e : ℝ) * (8 / (2 : ℝ) ^ r) =
    (8 * ((e : ℝ) + 1)) / (2 : ℝ) ^ r by ring]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [one_mul] using hg

def closedLogRatPrecise (p : ℕ) (q : ℚ) : ClosedInterval :=
  (closedLogNatPrecise (p + 1) q.num.natAbs).sub (closedLogNatPrecise (p + 1) q.den)

theorem closedLogRatPrecise_sound {q : ℚ} (hq : 0 < q) (p : ℕ) :
    (closedLogRatPrecise p q).Has (Real.log (q : ℝ)) := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hn : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum.ne'
  have hcast : (q : ℝ) = (q.num.natAbs : ℝ) / q.den := by
    rw [Rat.cast_def]
    congr 1
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
  rw [hcast, Real.log_div (by positivity) (by positivity)]
  exact ClosedInterval.has_sub (closedLogNatPrecise_sound hn _) (closedLogNatPrecise_sound q.den_pos _)

theorem closedLogRatPrecise_width {q : ℚ} (hq : 0 < q) (p : ℕ) :
    (closedLogRatPrecise p q).width ≤ 1 / (2 : ℝ) ^ p := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hn : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum.ne'
  unfold closedLogRatPrecise
  rw [ClosedInterval.width_sub]
  refine (add_le_add (closedLogNatPrecise_width hn _) (closedLogNatPrecise_width q.den_pos _)).trans ?_
  rw [pow_succ]
  ring_nf <;> exact le_rfl

end CatalanCore.Uniform.Content.Generic.Eval
