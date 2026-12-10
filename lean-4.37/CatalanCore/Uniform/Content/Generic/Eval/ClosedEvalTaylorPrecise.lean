module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalTaylorRows
public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalGammaHigh

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.Eval

def closedPreciseDigammaPoly (p : ℕ) (rows : ClosedTaylorRows) (t : ℚ) : ClosedInterval :=
  closedFromFixed (closedPreciseTaylorScale p) ((closedFixedHorner (-t) rows.psi).mulRat t)

def closedPreciseTrigammaPoly (p : ℕ) (rows : ClosedTaylorRows) (t : ℚ) : ClosedInterval :=
  closedFromFixed (closedPreciseTaylorScale p) (closedFixedHorner (-t) rows.psi1)

def closedPreciseGammaPoly (p : ℕ) (rows : ClosedTaylorRows) (t : ℚ) : ClosedInterval :=
  closedFromFixed (closedPreciseTaylorScale p) ((closedFixedHorner (-t) rows.gamma).mulRat (t ^ 2))

theorem closedPreciseDigammaPoly_sound (p d : ℕ) (t : ℚ) :
    (closedPreciseDigammaPoly p (closedPreciseTaylorRows p d) t).Has (digammaPoly (t : ℝ) d) := by
  have h := closedFixedHorner_sound (-t) (closedPreciseTaylorRows_sound p d).1
  rw [closedRealHorner_range, Rat.cast_neg] at h
  have hh := closedFromFixed_sound (closedOddScale_pos (p + 9)) (Iv.enc_mulRat h t)
  have he : (t : ℝ) * (∑ j ∈ Finset.range d, zT (j + 2) * (-(t : ℝ)) ^ j) = digammaPoly (t : ℝ) d := by
    unfold digammaPoly
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(t : ℝ) = (-1) * t by ring, mul_pow, pow_succ]
    ring
  rw [he] at hh
  exact hh

theorem closedPreciseTrigammaPoly_sound (p d : ℕ) (t : ℚ) :
    (closedPreciseTrigammaPoly p (closedPreciseTaylorRows p d) t).Has (trigammaPoly (t : ℝ) d) := by
  have h := closedFixedHorner_sound (-t) (closedPreciseTaylorRows_sound p d).2.1
  rw [closedRealHorner_range, Rat.cast_neg] at h
  have hh := closedFromFixed_sound (closedOddScale_pos (p + 9)) h
  have he : (∑ j ∈ Finset.range d, (((j : ℝ) + 1) * zT (j + 2)) * (-(t : ℝ)) ^ j) =
      trigammaPoly (t : ℝ) d := by
    unfold trigammaPoly
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(t : ℝ) = (-1) * t by ring, mul_pow]
    ring
  rw [he] at hh
  exact hh

theorem closedPreciseGammaPoly_sound (p d : ℕ) (t : ℚ) :
    (closedPreciseGammaPoly p (closedPreciseTaylorRows p d) t).Has (logGammaPolynomial (t : ℝ) d) := by
  have h := closedFixedHorner_sound (-t) (closedPreciseTaylorRows_sound p d).2.2
  rw [closedRealHorner_range, Rat.cast_neg] at h
  have hh := closedFromFixed_sound (closedOddScale_pos (p + 9)) (Iv.enc_mulRat h (t ^ 2))
  have he : (t : ℝ) ^ 2 * (∑ j ∈ Finset.range d, (zT (j + 2) / ((j : ℝ) + 2)) * (-(t : ℝ)) ^ j) =
      logGammaPolynomial (t : ℝ) d := by
    unfold logGammaPolynomial
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(t : ℝ) = (-1) * t by ring, mul_pow, pow_add]
    ring
  rw [Rat.cast_pow, he] at hh
  exact hh

private theorem closedPreciseTaylorScale_ge (p : ℕ) :
    (2 : ℝ) ^ (p + 10) ≤ (closedPreciseTaylorScale p : ℝ) := by
  unfold closedPreciseTaylorScale closedOddScale
  push_cast
  rw [show p + 9 + 1 = p + 10 by omega]
  linarith

private theorem scaledHorner_width (p d : ℕ) (x y : ℚ) (hx : |(x : ℝ)| ≤ 1 / 2)
    (hy : |(y : ℝ)| ≤ 1 / 2) {cs : List Iv} (hc : ∀ a ∈ cs, a.tickWidth ≤ 2) :
    (closedFromFixed (closedPreciseTaylorScale p) ((closedFixedHorner x cs).mulRat y)).width ≤
      6 / (2 : ℝ) ^ (p + 10) := by
  have h := closedFixedHorner_width x hx 2 (by norm_num) hc
  have hh := (closedFixedHorner x cs).tickWidth_mulRat y
  have hh' := mul_le_mul_of_nonneg_left h (abs_nonneg (y : ℝ))
  have hv : ((closedFixedHorner x cs).mulRat y).tickWidth ≤ 6 := by
    norm_num at hh'
    linarith only [hh, hh', hy]
  rw [closedFromFixed_width]
  exact (div_le_div_of_nonneg_right hv (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (closedPreciseTaylorScale_ge p))

theorem closedPreciseDigammaPoly_width (p d : ℕ) {t : ℚ} (ht : |(t : ℝ)| ≤ 1 / 2) :
    (closedPreciseDigammaPoly p (closedPreciseTaylorRows p d) t).width ≤ 6 / (2 : ℝ) ^ (p + 10) := by
  exact scaledHorner_width p d (-t) t (by simpa only [Rat.cast_neg, abs_neg] using ht) ht
    (closedPreciseTaylorRows_width p d).1

theorem closedPreciseTrigammaPoly_width (p d : ℕ) {t : ℚ} (ht : |(t : ℝ)| ≤ 1 / 2) :
    (closedPreciseTrigammaPoly p (closedPreciseTaylorRows p d) t).width ≤ 8 / (2 : ℝ) ^ (p + 10) := by
  have h := closedFixedHorner_width (-t) (by simpa only [Rat.cast_neg, abs_neg] using ht) 2
    (by norm_num) (closedPreciseTaylorRows_width p d).2.1
  norm_num at h
  unfold closedPreciseTrigammaPoly
  rw [closedFromFixed_width]
  exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (closedPreciseTaylorScale_ge p))

theorem closedPreciseGammaPoly_width (p d : ℕ) {t : ℚ} (ht : |(t : ℝ)| ≤ 1 / 2) :
    (closedPreciseGammaPoly p (closedPreciseTaylorRows p d) t).width ≤ 6 / (2 : ℝ) ^ (p + 10) := by
  have hsq : |((t ^ 2 : ℚ) : ℝ)| ≤ 1 / 2 := by
    rw [Rat.cast_pow, abs_of_nonneg (sq_nonneg _)]
    have h' := pow_le_pow_left₀ (abs_nonneg (t : ℝ)) ht 2
    rw [sq_abs] at h'
    norm_num at h'
    linarith only [h']
  exact scaledHorner_width p d (-t) (t ^ 2) (by simpa only [Rat.cast_neg, abs_neg] using ht)
    hsq (closedPreciseTaylorRows_width p d).2.2

end CatalanCore.Uniform.Content.Generic.Eval
