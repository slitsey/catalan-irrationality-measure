module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalStirling
public import CatalanCore.Uniform.Content.Generic.Eval.ZetaTable

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.Eval

def ClosedInterval.sum (f : ℕ → ClosedInterval) : ℕ → ClosedInterval
  | 0 => ClosedInterval.point 0
  | n + 1 => (ClosedInterval.sum f n).add (f n)

theorem ClosedInterval.has_sum {f : ℕ → ClosedInterval} {g : ℕ → ℝ} (n : ℕ)
    (hg : ∀ j < n, (f j).Has (g j)) :
    (ClosedInterval.sum f n).Has (∑ j ∈ Finset.range n, g j) := by
  induction n with
  | zero => simpa only [ClosedInterval.sum, Finset.range_zero, Finset.sum_empty, Rat.cast_zero] using
      ClosedInterval.has_point 0
  | succ n ih =>
    rw [ClosedInterval.sum, Finset.sum_range_succ]
    exact ClosedInterval.has_add (ih (fun j hj => hg j (Nat.lt_succ_of_lt hj))) (hg n (Nat.lt_succ_self n))

/-- Coefficient intervals for the Taylor series at 7/2. Shared with trigamma. -/
def closedZetaCoeff (j : ℕ) : ClosedInterval :=
  let v : ℚ := zTabZ.getD j 0
  (v / 2 ^ 64, (v + 2 ^ 26) / 2 ^ 64)

theorem closedZetaCoeff_sound {j : ℕ} (hj : j < 10) :
    (closedZetaCoeff j).Has (zT (j + 2)) := by
  unfold closedZetaCoeff ClosedInterval.Has
  push_cast
  exact zTab_ok j hj

/-- Subtract this many recurrence steps to reach a positive point at most one. -/
def closedUnitShift (q : ℚ) : ℕ := (⌈q⌉ - 1).toNat

theorem closedUnitShift_bounds {q : ℚ} (hq : 0 < q) :
    0 < q - (closedUnitShift q : ℚ) ∧ q - (closedUnitShift q : ℚ) ≤ 1 := by
  have hceil := Int.ceil_pos.mpr hq
  have hn : 0 ≤ ⌈q⌉ - 1 := by omega
  have hcast : (closedUnitShift q : ℚ) = (⌈q⌉ : ℚ) - 1 := by
    unfold closedUnitShift
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    push_cast
    rfl
  rw [hcast]
  have h₁ := Int.ceil_lt_add_one q
  have h₂ := Int.le_ceil q
  constructor <;> linarith

private def digammaTaylor (t : ℚ) : ClosedInterval :=
  ClosedInterval.sum (fun j => (closedZetaCoeff j).scale ((-1) ^ j * t ^ (j + 1))) 10

private theorem digammaTaylor_sound (t : ℚ) : (digammaTaylor t).Has (taylorPoly (t : ℝ)) := by
  unfold digammaTaylor taylorPoly
  refine ClosedInterval.has_sum 10 (fun j hj => ?_)
  have h := ClosedInterval.has_scale (closedZetaCoeff_sound hj) ((-1) ^ j * t ^ (j + 1))
  push_cast at h
  convert h using 1
  ring

private def psiIncrement (q : ℚ) (n : ℕ) : ℚ := closedSum (fun j => 1 / (q + j)) n

private theorem psiIncrement_cast (q : ℚ) (n : ℕ) :
    (psiIncrement q n : ℝ) = ∑ j ∈ Finset.range n, 1 / ((q : ℝ) + (j : ℝ)) := by
  rw [psiIncrement, closedSum_cast]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  rfl

/-- Digamma relative to its common Taylor centre. -/
def closedPsiDelta (q : ℚ) : ClosedInterval :=
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  let correction := psiIncrement y n - psiIncrement y 3
  ((digammaTaylor t).add (ClosedInterval.point correction)).add
    (ClosedInterval.symmetric 0 (7 / 10 ^ 7 * |t| ^ 11))

theorem closedPsiDelta_sound {q : ℚ} (hq : 0 < q) :
    (closedPsiDelta q).Has (psiR (q : ℝ) - psiR (7 / 2)) := by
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
  have hq' : (q : ℝ) = (y : ℝ) + (n : ℝ) := by
    unfold y
    push_cast
    ring
  have hz : 7 / 2 + (t : ℝ) = (y : ℝ) + 3 := by rw [ht']; ring
  have hp := closed_psi_shift hy' n
  have h3 := closed_psi_shift hy' 3
  rw [← hq', ← psiIncrement_cast y n] at hp
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, ← psiIncrement_cast y 3] at h3
  have hr := psi_taylor (t : ℝ) ht
  rw [hz, h3] at hr
  have hrem : (ClosedInterval.symmetric 0 (7 / 10 ^ 7 * |t| ^ 11)).Has
      (psiR (q : ℝ) - psiR (7 / 2) -
        (taylorPoly (t : ℝ) + ((psiIncrement y n - psiIncrement y 3 : ℚ) : ℝ))) := by
    apply ClosedInterval.has_symmetric
    push_cast
    norm_num at hr ⊢
    convert hr using 2
    rw [hp]
    ring
  have hbase := ClosedInterval.has_add (digammaTaylor_sound t)
    (ClosedInterval.has_point (psiIncrement y n - psiIncrement y 3))
  simpa only [closedPsiDelta, add_sub_cancel] using ClosedInterval.has_add hbase hrem

/-- The shared value of digamma at 7/2. -/
def closedPsiCentre (k : ℕ) : ClosedInterval :=
  ((ClosedInterval.point (46 / 15)).sub ((closedLogNat (k + 2) 2).scale 2)).sub (closedEuler k)

theorem closedPsiCentre_sound (k : ℕ) : (closedPsiCentre k).Has (psiR (7 / 2)) := by
  have h1 := ClosedInterval.has_sub (ClosedInterval.has_point (46 / 15))
    (ClosedInterval.has_scale (closedLogNat_sound (by decide : 0 < (2 : ℕ)) (k + 2)) 2)
  have h2 := ClosedInterval.has_sub h1 (closedEuler_sound k)
  have he : psiR (7 / 2) = ((46 / 15 : ℚ) : ℝ) -
      ((2 : ℚ) : ℝ) * Real.log (2 : ℕ) - Real.eulerMascheroniConstant := by
    push_cast
    norm_num
    linarith [psiR_centre]
  rw [he]
  exact h2

end CatalanCore.Uniform.Content.Generic.Eval

