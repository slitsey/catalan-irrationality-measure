module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalPsi
public import CatalanCore.Uniform.Content.Generic.UR.IntegrationTail

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.Eval

open CatalanCore.Uniform.Content.Generic.UR (psi1R psi1R_hasSum)

private theorem squareGeometric (v : ℝ) (hv : 1 + v ≠ 0) (D : ℕ) :
    1 / (1 + v) ^ 2 = (∑ j ∈ Finset.range D, ((j : ℝ) + 1) * (-v) ^ j) +
      (-v) ^ D * ((D : ℝ) + 1 + D * v) / (1 + v) ^ 2 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
    field_simp
    ring

private theorem squareGeometric_remainder {t u : ℝ} (ht : |t| ≤ 1 / 2)
    (hu : 7 / 2 ≤ u) (D : ℕ) :
    |1 / (u + t) ^ 2 - ∑ j ∈ Finset.range D,
        (((j : ℝ) + 1) * (-1) ^ j * t ^ j) * (u⁻¹) ^ (j + 2)| ≤
      (2 * ((D : ℝ) + 1) * (1 / 7 : ℝ) ^ D) * (u⁻¹) ^ 2 := by
  let v := t / u
  have hu' : 0 < u := by linarith
  have hv' : |v| ≤ 1 / 7 := by
    change |t / u| ≤ 1 / 7
    rw [abs_div, abs_of_pos hu', div_le_iff₀ hu']
    linarith
  have hv := abs_le.mp hv'
  have hden : 0 < 1 + v := by linarith [hv.1]
  have hEq : 1 / (u + t) ^ 2 = (u⁻¹) ^ 2 * (1 / (1 + v) ^ 2) := by
    dsimp [v]
    have hout : 0 < u + t := by linarith [(abs_le.mp ht).1]
    field_simp
  have hpoly : (∑ j ∈ Finset.range D,
      (((j : ℝ) + 1) * (-1) ^ j * t ^ j) * (u⁻¹) ^ (j + 2)) =
      (u⁻¹) ^ 2 * ∑ j ∈ Finset.range D, ((j : ℝ) + 1) * (-v) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hp : (-v) ^ j = (-1) ^ j * t ^ j * (u⁻¹) ^ j := by
      rw [show -v = (-1) * t * u⁻¹ by dsimp [v]; rw [div_eq_mul_inv]; ring,
        mul_pow, mul_pow]
    rw [hp, pow_add]
    ring
  rw [hEq, hpoly, ← mul_sub, squareGeometric v hden.ne' D, add_sub_cancel_left,
    abs_mul, abs_of_nonneg (sq_nonneg _)]
  rw [mul_comm ((u⁻¹) ^ 2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos (pow_pos hden 2),
    div_le_iff₀ (pow_pos hden 2)]
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have ha : 0 ≤ (D : ℝ) + 1 + D * v := by
    nlinarith [mul_le_mul_of_nonneg_left hv.1 hD]
  have hb : (D : ℝ) + 1 + D * v ≤ 2 * ((D : ℝ) + 1) * (1 + v) ^ 2 := by
    have hs : (6 / 7 : ℝ) ^ 2 ≤ (1 + v) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [hv.1]) 2
    have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * ((D : ℝ) + 1) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hv.2 hD]
  rw [abs_of_nonneg ha]
  have ht' := pow_le_pow_left₀ (abs_nonneg v) hv' D
  have hh := mul_le_mul ht' hb ha (by positivity : 0 ≤ (1 / 7 : ℝ) ^ D)
  convert hh using 1
  ring

noncomputable def trigammaPoly (t : ℝ) (D : ℕ) : ℝ :=
  ∑ j ∈ Finset.range D, (((j : ℝ) + 1) * (-1) ^ j * t ^ j) * zT (j + 2)

private theorem trigammaPoly_hasSum (t : ℝ) (D : ℕ) :
    HasSum (fun n : ℕ => ∑ j ∈ Finset.range D,
      (((j : ℝ) + 1) * (-1) ^ j * t ^ j) * ((((n : ℝ) + 7 / 2)⁻¹) ^ (j + 2)))
      (trigammaPoly t D) := by
  induction D with
  | zero => simp [trigammaPoly]
  | succ D ih =>
    simp only [trigammaPoly, Finset.sum_range_succ] at ih ⊢
    exact ih.add ((summable_zT (show 2 ≤ D + 2 by omega)).hasSum.mul_left _)

theorem closed_trigamma_taylor {t : ℝ} (ht : |t| ≤ 1 / 2) (D : ℕ) :
    |psi1R (7 / 2 + t) - trigammaPoly t D| ≤
      2 * ((D : ℝ) + 1) * (1 / 7 : ℝ) ^ D := by
  let e := fun n : ℕ => 1 / ((n : ℝ) + (7 / 2 + t)) ^ 2 -
    ∑ j ∈ Finset.range D, (((j : ℝ) + 1) * (-1) ^ j * t ^ j) *
      (((n : ℝ) + 7 / 2)⁻¹) ^ (j + 2)
  let C := 2 * ((D : ℝ) + 1) * (1 / 7 : ℝ) ^ D
  let b := fun n : ℕ => C * (((n : ℝ) + 7 / 2)⁻¹) ^ 2
  have hy : (0 : ℝ) < 7 / 2 + t := by linarith [(abs_le.mp ht).1]
  have he : HasSum e (psi1R (7 / 2 + t) - trigammaPoly t D) :=
    (psi1R_hasSum hy).sub (trigammaPoly_hasSum t D)
  have hb : HasSum b (C * zT 2) :=
    (summable_zT (show 2 ≤ 2 by omega)).hasSum.mul_left C
  have hpt (n : ℕ) : |e n| ≤ b n := by
    have hu : (7 / 2 : ℝ) ≤ (n : ℝ) + 7 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa only [e, b, C, add_assoc] using squareGeometric_remainder ht hu D
  have h₁ : -(C * zT 2) ≤ psi1R (7 / 2 + t) - trigammaPoly t D :=
    by
      rw [← hb.neg.tsum_eq, ← he.tsum_eq]
      exact hb.neg.summable.tsum_le_tsum (fun n => (abs_le.mp (hpt n)).1) he.summable
  have h₂ : psi1R (7 / 2 + t) - trigammaPoly t D ≤ C * zT 2 :=
    by
      rw [← he.tsum_eq, ← hb.tsum_eq]
      exact he.summable.tsum_le_tsum (fun n => (abs_le.mp (hpt n)).2) hb.summable
  have hZ : zT 2 ≤ 1 := zT_two_enclose.2.trans (by norm_num)
  exact (abs_le.mpr ⟨h₁, h₂⟩).trans
    (mul_le_of_le_one_right (by dsimp [C]; positivity) hZ)

theorem closed_psi1_shift {x : ℝ} (hx : 0 < x) (n : ℕ) :
    psi1R (x + n) = psi1R x - ∑ j ∈ Finset.range n, 1 / (x + j) ^ 2 := by
  have h₁ := psi1R_hasSum hx
  have h₂ := psi1R_hasSum (y := x + n) (by positivity)
  have hs := h₁.summable.sum_add_tsum_nat_add n
  have hc : (∑' j : ℕ, 1 / (((j + n : ℕ) : ℝ) + x) ^ 2) =
      ∑' j : ℕ, 1 / ((j : ℝ) + (x + n)) ^ 2 := by
    apply tsum_congr
    intro j
    push_cast
    ring
  rw [hc, h₁.tsum_eq, h₂.tsum_eq] at hs
  have hc' : (∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + x) ^ 2) =
      ∑ j ∈ Finset.range n, (1 : ℝ) / (x + j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [add_comm]
  rw [hc'] at hs
  linarith

private def trigammaTaylor (t : ℚ) : ClosedInterval :=
  ClosedInterval.sum (fun j => (closedZetaCoeff j).scale (((j : ℚ) + 1) * (-1) ^ j * t ^ j)) 10

private theorem trigammaTaylor_sound (t : ℚ) : (trigammaTaylor t).Has (trigammaPoly (t : ℝ) 10) := by
  unfold trigammaTaylor trigammaPoly
  refine ClosedInterval.has_sum 10 (fun j hj => ?_)
  have h := ClosedInterval.has_scale (closedZetaCoeff_sound hj) (((j : ℚ) + 1) * (-1) ^ j * t ^ j)
  push_cast at h
  exact h

private def psi1Increment (q : ℚ) (n : ℕ) : ℚ := closedSum (fun j => 1 / (q + j) ^ 2) n

private theorem psi1Increment_cast (q : ℚ) (n : ℕ) :
    (psi1Increment q n : ℝ) = ∑ j ∈ Finset.range n, 1 / ((q : ℝ) + (j : ℝ)) ^ 2 := by
  rw [psi1Increment, closedSum_cast]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  rfl

/-- Trigamma from the same coefficient table as the digamma evaluation, with the differentiated Taylor remainder. -/
def closedTrigamma (q : ℚ) : ClosedInterval :=
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  let correction := psi1Increment y 3 - psi1Increment y n
  ((trigammaTaylor t).add (ClosedInterval.point correction)).add
    (ClosedInterval.symmetric 0 (22 / 7 ^ 10))

theorem closedTrigamma_sound {q : ℚ} (hq : 0 < q) :
    (closedTrigamma q).Has (psi1R (q : ℝ)) := by
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  obtain ⟨hy, hy1⟩ := closedUnitShift_bounds hq
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1' : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  have ht' : (t : ℝ) = (y : ℝ) - 1 / 2 := by
    unfold t
    push_cast
    norm_num
  have ht : |(t : ℝ)| ≤ 1 / 2 := by
    rw [ht', abs_le]
    constructor <;> linarith
  have hq' : (q : ℝ) = (y : ℝ) + (n : ℝ) := by unfold y; push_cast; ring
  have hz : 7 / 2 + (t : ℝ) = (y : ℝ) + 3 := by rw [ht']; ring
  have hp := closed_psi1_shift hy' n
  have h3 := closed_psi1_shift hy' 3
  rw [← hq', ← psi1Increment_cast y n] at hp
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, ← psi1Increment_cast y 3] at h3
  have hr := closed_trigamma_taylor ht 10
  rw [hz, h3] at hr
  have hrem : (ClosedInterval.symmetric 0 (22 / 7 ^ 10)).Has
      (psi1R (q : ℝ) - (trigammaPoly (t : ℝ) 10 +
        ((psi1Increment y 3 - psi1Increment y n : ℚ) : ℝ))) := by
    apply ClosedInterval.has_symmetric
    push_cast
    norm_num at hr ⊢
    convert hr using 2
    rw [hp]
    ring
  have hb := ClosedInterval.has_add (trigammaTaylor_sound t)
    (ClosedInterval.has_point (psi1Increment y 3 - psi1Increment y n))
  have hh := ClosedInterval.has_add hb hrem
  convert hh using 1 <;> first | rfl | ring

end CatalanCore.Uniform.Content.Generic.Eval

