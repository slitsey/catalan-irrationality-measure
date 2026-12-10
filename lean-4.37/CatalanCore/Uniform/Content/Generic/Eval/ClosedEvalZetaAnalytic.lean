module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalLog
public import CatalanCore.Uniform.Content.Generic.Eval.ZetaTable
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open Set

namespace CatalanCore.Uniform.Content.Generic.Eval

private noncomputable def powerDiff (p : ℕ) : ℕ → ℝ → ℝ
  | 0, x => x⁻¹ ^ p
  | j + 1, x => powerDiff p j x - powerDiff p j (x + 1)

private theorem powerDiff_deriv (p d : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerDiff p d) (-(p : ℝ) * powerDiff (p + 1) d x) x := by
  induction d generalizing x with
  | zero =>
    have h := hasDerivAt_zpow (-(p : ℤ)) x (Or.inl hx.ne')
    rw [show -(p : ℤ) - 1 = -((p + 1 : ℕ) : ℤ) by push_cast; ring] at h
    simpa only [powerDiff, Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow] using h
  | succ d ih =>
    have hshift := (ih (x := x + 1) (by positivity)).comp x ((hasDerivAt_id x).add_const 1)
    have h := (ih hx).sub hshift
    convert h using 1
    · ext y
      rfl
    · simp only [powerDiff, mul_one]
      ring

private theorem powerDiff_bounds (d p : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ powerDiff p d x ∧ powerDiff p d x ≤ x⁻¹ ^ p := by
  induction d generalizing p x with
  | zero => exact ⟨pow_nonneg (inv_nonneg.mpr hx.le) p, le_rfl⟩
  | succ d ih =>
    have hdiff : AntitoneOn (powerDiff p d) (Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
      · intro y hy
        exact (powerDiff_deriv p d (mem_Ioi.mp hy)).continuousAt.continuousWithinAt
      · rw [isOpen_Ioi.interior_eq]
        intro y hy
        exact (powerDiff_deriv p d (mem_Ioi.mp hy)).differentiableAt.differentiableWithinAt
      · rw [isOpen_Ioi.interior_eq]
        intro y hy
        rw [(powerDiff_deriv p d (mem_Ioi.mp hy)).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg p))
          (ih (p := p + 1) (mem_Ioi.mp hy)).1
    have hx1 : 0 < x + 1 := by positivity
    exact ⟨sub_nonneg.mpr (hdiff hx hx1 (by linarith)),
      (sub_le_self _ (ih (p := p) hx1).1).trans (ih (p := p) hx).2⟩

noncomputable def eulerAlt (g : ℕ → ℝ) : ℝ := ∑' n : ℕ, (-1) ^ n * g n

private theorem signedSummable {g : ℕ → ℝ} (hg : Summable g) :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n * g n) := by
  refine hg.norm.of_norm_bounded (fun n => ?_)
  rw [norm_mul, norm_pow]
  norm_num

private theorem eulerAlt_delta {g : ℕ → ℝ} (hg : Summable g) :
    eulerAlt (fun n => g n - g (n + 1)) = 2 * eulerAlt g - g 0 := by
  have hshift : Summable (fun n : ℕ => g (n + 1)) := (summable_nat_add_iff 1).mpr hg
  have hs := (signedSummable hg).sum_add_tsum_nat_add 1
  have he : (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * g (n + 1)) =
      -eulerAlt (fun n => g (n + 1)) := by
    rw [eulerAlt, ← tsum_neg]
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring
  rw [Finset.sum_range_one, pow_zero, one_mul, he] at hs
  have h : eulerAlt (fun n => g n - g (n + 1)) =
      eulerAlt g - eulerAlt (fun n => g (n + 1)) := by
    unfold eulerAlt
    simp only [mul_sub]
    exact (signedSummable hg).tsum_sub (signedSummable hshift)
  rw [h]
  change g 0 + -eulerAlt (fun n => g (n + 1)) = eulerAlt g at hs
  linarith

private noncomputable def eulerSeq (p d n : ℕ) : ℝ :=
  powerDiff p d (1 + (n : ℝ))

private theorem eulerSeq_succ (p d : ℕ) :
    eulerSeq p (d + 1) = fun n => eulerSeq p d n - eulerSeq p d (n + 1) := by
  funext n
  simp only [eulerSeq, powerDiff, Nat.cast_add, Nat.cast_one, add_assoc]

private theorem squareRef : HasSum (fun n : ℕ => ((1 + (n : ℝ))⁻¹) ^ 2)
    (Real.pi ^ 2 / 6) := by
  have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add 1
  have h' : ∑' n : ℕ, ((1 + (n : ℝ))⁻¹) ^ 2 = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    apply tsum_congr
    intro n
    push_cast
    rw [add_comm (1 : ℝ), inv_pow, one_div]
  have hsum : Summable (fun n : ℕ => ((1 + (n : ℝ))⁻¹) ^ 2) := by
    refine ((summable_nat_add_iff 1).mpr hasSum_zeta_two.summable).congr (fun n => ?_)
    push_cast
    rw [add_comm (1 : ℝ), inv_pow, one_div]
  have ht := hsum.hasSum
  rw [h'] at ht
  rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), div_zero,
    zero_add, hasSum_zeta_two.tsum_eq] at h
  rwa [h] at ht

private theorem eulerSeq_le {p : ℕ} (hp : 2 ≤ p) (d n : ℕ) :
    0 ≤ eulerSeq p d n ∧ eulerSeq p d n ≤ ((1 + (n : ℝ))⁻¹) ^ 2 := by
  have hx : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hx1 : (1 + (n : ℝ))⁻¹ ≤ 1 := (inv_le_one₀ hx).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨hl, hu⟩ := powerDiff_bounds d p hx
  exact ⟨hl, hu.trans (pow_le_pow_of_le_one (inv_nonneg.mpr hx.le) hx1 hp)⟩

private theorem eulerSeq_summable {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    Summable (eulerSeq p d) := by
  apply Summable.of_nonneg_of_le (fun n => (eulerSeq_le hp d n).1)
    (fun n => (eulerSeq_le hp d n).2) squareRef.summable

private theorem eulerAlt_bound {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    |eulerAlt (eulerSeq p d)| ≤ 2 := by
  let F := fun n : ℕ => (-1 : ℝ) ^ n * eulerSeq p d n
  have hnorm : ∀ n : ℕ, ‖F n‖ ≤ ((1 + (n : ℝ))⁻¹) ^ 2 := by
    intro n
    dsimp [F]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (eulerSeq_le hp d n).1]
    exact (eulerSeq_le hp d n).2
  have hs := (signedSummable (eulerSeq_summable hp d)).norm
  have h := (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hnorm squareRef.summable).trans_eq squareRef.tsum_eq)
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos,
      mul_nonneg Real.pi_pos.le (show 0 ≤ 3.15 - Real.pi by linarith [Real.pi_lt_d2])]
  exact (by simpa only [eulerAlt, Real.norm_eq_abs] using h : |eulerAlt (eulerSeq p d)| ≤ _).trans hpi

noncomputable def eulerApproximant : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | d + 1, g => (g 0 + eulerApproximant d (fun n => g n - g (n + 1))) / 2

private theorem eulerAlt_approx_eq {p : ℕ} (hp : 2 ≤ p) (D d : ℕ) :
    eulerAlt (eulerSeq p d) = eulerApproximant D (eulerSeq p d) +
      eulerAlt (eulerSeq p (d + D)) / 2 ^ D := by
  induction D generalizing d with
  | zero => simp [eulerApproximant]
  | succ D ih =>
    have h := eulerAlt_delta (eulerSeq_summable hp d)
    rw [← eulerSeq_succ, ih (d + 1)] at h
    have he : d + 1 + D = d + (D + 1) := by omega
    rw [he] at h
    rw [eulerApproximant, ← eulerSeq_succ, pow_succ]
    rw [show eulerAlt (eulerSeq p (d + (D + 1))) / (2 ^ D * 2) =
      (eulerAlt (eulerSeq p (d + (D + 1))) / 2 ^ D) / 2 by ring]
    linarith

theorem reciprocal_euler_error {p : ℕ} (hp : 2 ≤ p) (D : ℕ) :
    |eulerAlt (fun n : ℕ => ((1 + (n : ℝ))⁻¹) ^ p) -
      eulerApproximant D (fun n : ℕ => ((1 + (n : ℝ))⁻¹) ^ p)| ≤ 2 / 2 ^ D := by
  change |eulerAlt (eulerSeq p 0) - eulerApproximant D (eulerSeq p 0)| ≤ _
  rw [eulerAlt_approx_eq hp D 0, add_sub_cancel_left, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ D)]
  exact div_le_div_of_nonneg_right (eulerAlt_bound hp (0 + D)) (by positivity)

end CatalanCore.Uniform.Content.Generic.Eval

