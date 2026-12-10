module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalTaylorPrecise
public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalRecurrence

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.Eval

open CatalanCore.Uniform.Content.Generic.UR (psi1R)

theorem closedTaylorWindow {q : ℚ} (hq : 0 < q) :
    let n := closedUnitShift q
    let y := q - (n : ℚ)
    let t := y - 1 / 2
    0 < y ∧ |(t : ℝ)| ≤ 1 / 2 ∧ (q : ℝ) = (y : ℝ) + n ∧
      7 / 2 + (t : ℝ) = (y : ℝ) + 3 := by
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  obtain ⟨hy, hy₁⟩ := closedUnitShift_bounds hq
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hy₁' : (y : ℝ) ≤ 1 := by exact_mod_cast hy₁
  have ht : (t : ℝ) = (y : ℝ) - 1 / 2 := by
    unfold t
    push_cast
    norm_num
  refine ⟨hy, ?_, ?_, ?_⟩
  · change |(t : ℝ)| ≤ _
    rw [ht, abs_le]
    constructor <;> linarith
  · change (q : ℝ) = (y : ℝ) + n
    unfold y
    push_cast
    ring
  · change 7 / 2 + (t : ℝ) = (y : ℝ) + 3
    rw [ht]
    ring

private theorem degree_growth (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) + 1 ≤ 2 * (7 / 4 : ℝ) ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 0
    · subst d; norm_num
    · have hd' : 1 ≤ d := by omega
      have hd'' : (1 : ℝ) ≤ d := by exact_mod_cast hd'
      rw [Nat.cast_succ, pow_succ]
      have hu := mul_le_mul_of_nonneg_right (ih hd') (by norm_num : (0 : ℝ) ≤ 7 / 4)
      linarith only [hu, hd'']

def closedTaylorRadius (d : ℕ) : ℚ := 1 / 7 ^ d

theorem closedTaylorRemainder_width (p : ℕ) :
    let d := closedPreciseTaylorDegree p
    4 * ((d : ℝ) + 1) * (closedTaylorRadius d : ℝ) ≤ 1 / (2 : ℝ) ^ (p + 12) := by
  let d := closedPreciseTaylorDegree p
  have hd : 1 ≤ d := by unfold d closedPreciseTaylorDegree; omega
  have he : p + 15 ≤ 2 * d := by unfold d closedPreciseTaylorDegree; omega
  have hg := degree_growth d hd
  have h₂ : (2 : ℝ) ^ (p + 15) ≤ (4 : ℝ) ^ d := by
    refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he).trans_eq ?_
    rw [pow_mul]
    norm_num
  change 4 * ((d : ℝ) + 1) * (closedTaylorRadius d : ℝ) ≤ _
  unfold closedTaylorRadius
  push_cast
  calc
    _ ≤ 4 * (2 * (7 / 4 : ℝ) ^ d) * (1 / 7 ^ d) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hg (by norm_num)) (by positivity)
    _ = 8 / (4 : ℝ) ^ d := by
      rw [div_pow]
      field_simp
      <;> ring
    _ ≤ 8 / (2 : ℝ) ^ (p + 15) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h₂
    _ = _ := by
      rw [show p + 15 = (p + 12) + 3 by omega, pow_add]
      norm_num
      field_simp
      <;> ring

def closedPsiDeltaPrecise (p : ℕ) (rows : ClosedTaylorRows) (q : ℚ) : ClosedInterval :=
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  let a := closedPreciseDigammaPoly p rows t
  let r := closedReciprocalCorrection p y n false
  (a.add r).add (ClosedInterval.symmetric 0 (closedTaylorRadius (closedPreciseTaylorDegree p)))

theorem closedPsiDeltaPrecise_sound (p : ℕ) {q : ℚ} (hq : 0 < q) :
    let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
    (closedPsiDeltaPrecise p rows q).Has (psiR (q : ℝ) - psiR (7 / 2)) := by
  let d := closedPreciseTaylorDegree p
  let rows := closedPreciseTaylorRows p d
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  obtain ⟨hy, ht, hq', hz⟩ := closedTaylorWindow hq
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hp := closed_psi_shift hy' n
  have h3 := closed_psi_shift hy' 3
  rw [← hq'] at hp
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, ← hz] at h3
  let a := digammaPoly (t : ℝ) d
  let c := reciprocalSumReal (y : ℝ) false n - reciprocalSumReal (y : ℝ) false 3
  have hc : psiR (q : ℝ) - psiR (7 / 2) - (a + c) =
      psiR (7 / 2 + (t : ℝ)) - psiR (7 / 2) - a := by
    unfold c reciprocalSumReal
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hp, h3]
    ring
  have hrem : (ClosedInterval.symmetric 0 (closedTaylorRadius d)).Has
      (psiR (q : ℝ) - psiR (7 / 2) - (a + c)) := by
    apply ClosedInterval.has_symmetric
    rw [hc]
    unfold closedTaylorRadius
    push_cast
    have h := digamma_taylor_general ht d
    rw [div_pow, one_pow] at h
    simpa only [sub_zero, a] using h
  have h := ClosedInterval.has_add
    (ClosedInterval.has_add (closedPreciseDigammaPoly_sound p d t)
      (closedReciprocalCorrection_sound hy p n false)) hrem
  change ClosedInterval.Has _ (a + c + (psiR (q : ℝ) - psiR (7 / 2) - (a + c))) at h
  rw [show a + c + (psiR (q : ℝ) - psiR (7 / 2) - (a + c)) =
    psiR (q : ℝ) - psiR (7 / 2) by ring] at h
  exact h

def closedTrigammaPrecise (p : ℕ) (rows : ClosedTaylorRows) (q : ℚ) : ClosedInterval :=
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  let d := closedPreciseTaylorDegree p
  let a := closedPreciseTrigammaPoly p rows t
  let r := closedReciprocalCorrection p y n true
  let pad := ClosedInterval.symmetric 0 (2 * ((d : ℚ) + 1) * closedTaylorRadius d)
  (a.sub r).add pad

theorem closedTrigammaPrecise_sound (p : ℕ) {q : ℚ} (hq : 0 < q) :
    let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
    (closedTrigammaPrecise p rows q).Has (psi1R (q : ℝ)) := by
  let d := closedPreciseTaylorDegree p
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  obtain ⟨hy, ht, hq', hz⟩ := closedTaylorWindow hq
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hp := closed_psi1_shift hy' n
  have h3 := closed_psi1_shift hy' 3
  rw [← hq'] at hp
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, ← hz] at h3
  let a := trigammaPoly (t : ℝ) d
  let c := reciprocalSumReal (y : ℝ) true n - reciprocalSumReal (y : ℝ) true 3
  have hc : psi1R (q : ℝ) - (a - c) = psi1R (7 / 2 + (t : ℝ)) - a := by
    unfold c reciprocalSumReal
    simp only [↓reduceIte]
    rw [hp, h3]
    ring
  have hrem : (ClosedInterval.symmetric 0 (2 * ((d : ℚ) + 1) * closedTaylorRadius d)).Has
      (psi1R (q : ℝ) - (a - c)) := by
    apply ClosedInterval.has_symmetric
    rw [hc]
    unfold closedTaylorRadius
    push_cast
    simpa only [sub_zero, div_pow, one_pow, a] using closed_trigamma_taylor ht d
  have h := ClosedInterval.has_add
    (ClosedInterval.has_sub (closedPreciseTrigammaPoly_sound p d t)
      (closedReciprocalCorrection_sound hy p n true)) hrem
  change ClosedInterval.Has _ (a - c + (psi1R (q : ℝ) - (a - c))) at h
  rw [show a - c + (psi1R (q : ℝ) - (a - c)) = psi1R (q : ℝ) by ring] at h
  exact h


theorem closedPsiDeltaPrecise_width (p : ℕ) {q : ℚ} (hq : 0 < q) :
    let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
    (closedPsiDeltaPrecise p rows q).width ≤ 1 / (2 : ℝ) ^ p := by
  let d := closedPreciseTaylorDegree p
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  obtain ⟨hy, ht, _, _⟩ := closedTaylorWindow hq
  have ha := closedPreciseDigammaPoly_width p d ht
  have hc := closedReciprocalCorrection_width hy p n false
  have hr := closedTaylorRemainder_width p
  have h₀ : (0 : ℝ) ≤ (closedTaylorRadius d : ℚ) := by
    unfold closedTaylorRadius
    push_cast
    positivity
  have hr' : 2 * (closedTaylorRadius d : ℝ) ≤ 1 / (2 : ℝ) ^ (p + 12) := by
    refine le_trans ?_ hr
    have h := mul_nonneg (show 0 ≤ (4 * (d : ℝ) + 2) by positivity) h₀
    nlinarith only [h]
  unfold closedPsiDeltaPrecise
  dsimp only
  rw [ClosedInterval.width_add, ClosedInterval.width_add, ClosedInterval.width_symmetric]
  refine (add_le_add (add_le_add ha hc) hr').trans ?_
  rw [pow_add (2 : ℝ) p 10, pow_add (2 : ℝ) p 6, pow_add (2 : ℝ) p 12]
  norm_num
  field_simp
  <;> nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]

theorem closedTrigammaPrecise_width (p : ℕ) {q : ℚ} (hq : 0 < q) :
    let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
    (closedTrigammaPrecise p rows q).width ≤ 1 / (2 : ℝ) ^ p := by
  let d := closedPreciseTaylorDegree p
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  obtain ⟨hy, ht, _, _⟩ := closedTaylorWindow hq
  have ha := closedPreciseTrigammaPoly_width p d ht
  have hc := closedReciprocalCorrection_width hy p n true
  have hr := closedTaylorRemainder_width p
  have hr' : 2 * ((2 * ((d : ℚ) + 1) * closedTaylorRadius d : ℚ) : ℝ) ≤
      1 / (2 : ℝ) ^ (p + 12) := by
    push_cast
    change _ ≤ _ at hr
    nlinarith only [hr]
  unfold closedTrigammaPrecise
  dsimp only
  rw [ClosedInterval.width_add, ClosedInterval.width_sub, ClosedInterval.width_symmetric]
  refine (add_le_add (add_le_add ha hc) hr').trans ?_
  rw [pow_add (2 : ℝ) p 10, pow_add (2 : ℝ) p 6, pow_add (2 : ℝ) p 12]
  norm_num
  field_simp
  <;> nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]

end CatalanCore.Uniform.Content.Generic.Eval
