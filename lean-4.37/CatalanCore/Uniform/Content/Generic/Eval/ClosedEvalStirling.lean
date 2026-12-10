module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalLog
public import CatalanCore.Uniform.Content.Generic.Eval.PsiTaylor
public import CatalanCore.Carried.Stirling.Analysis.SpecialFunctions.Gamma.Stirling.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import CatalanCore.Carried.Stirling.Analysis.SpecialFunctions.Integrals.PeriodicStieltjes

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open MeasureTheory Set

namespace CatalanCore.Uniform.Content.Generic.Eval

def closedSum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => closedSum f n + f n

theorem closedSum_cast (f : ℕ → ℚ) (n : ℕ) :
    (closedSum f n : ℝ) = ∑ j ∈ Finset.range n, (f j : ℝ) := by
  induction n with
  | zero => simp [closedSum]
  | succ n ih => rw [closedSum, Rat.cast_add, ih, Finset.sum_range_succ]

def closedProduct (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => closedProduct q n * (q + n)

theorem closedProduct_pos {q : ℚ} (hq : 0 < q) (n : ℕ) :
    0 < closedProduct q n := by
  induction n with
  | zero => simp [closedProduct]
  | succ n ih => simp only [closedProduct]; positivity

theorem logGamma_shift {q : ℚ} (hq : 0 < q) (n : ℕ) :
    Real.log (Real.Gamma ((q : ℝ) + (n : ℝ))) =
      Real.log (Real.Gamma (q : ℝ)) + Real.log (closedProduct q n : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  induction n with
  | zero => simp [closedProduct]
  | succ n ih =>
    have h : 0 < (q : ℝ) + (n : ℝ) := by positivity
    have hP : (0 : ℝ) < closedProduct q n := by exact_mod_cast closedProduct_pos hq n
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one h.ne', Real.log_mul h.ne'
      (Real.Gamma_pos_of_pos h).ne', ih, closedProduct, Rat.cast_mul, Rat.cast_add,
      Rat.cast_natCast, Real.log_mul hP.ne' h.ne']
    ring

/-- The norm bound for the carried periodic Stieltjes integral on the positive axis. -/
private theorem real_stieltjes_bound {x : ℝ} (hx : 0 < x) (j : ℕ) :
    ‖∫ t : ℝ in Ioi 0, (((Int.fract t - Int.fract t ^ 2) / 2 : ℝ) : ℂ) /
      ((x : ℂ) + t) ^ (j + 2)‖ ≤ 1 / (8 * (j + 1 : ℝ) * x ^ (j + 1)) := by
  have h := TauCeti.norm_integral_Ioi_fract_sub_fract_sq_div_add_pow_le j (x : ℂ)
  simpa only [Complex.arg_ofReal_of_nonneg hx.le, zero_div, Real.cos_zero, one_pow,
    mul_one, Complex.norm_real, Real.norm_of_nonneg hx.le] using h

/-- Positive-axis Stirling error, from Nemes (2015), §2, (2.5), via the carried
Stieltjes representation. -/
theorem closed_stirling_remainder {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x +
      Real.log (2 * Real.pi) / 2)| ≤ 1 / (8 * x) := by
  have hx' : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have h := real_stieltjes_bound hx 0
  rw [← TauCeti.stirlingRemainder_eq_integral hx', TauCeti.stirlingRemainder_ofReal hx,
    Complex.norm_real, Real.norm_eq_abs] at h
  simpa using h

/-- Positive-axis derivative of the same Stirling remainder. -/
theorem closed_digamma_remainder {x : ℝ} (hx : 0 < x) :
    |psiR x - (Real.log x - 1 / (2 * x))| ≤ 1 / (8 * x ^ 2) := by
  have hx' : (x : ℂ) ∈ Complex.slitPlane ∪ {0} :=
    Or.inl (Complex.ofReal_mem_slitPlane.mpr hx)
  have h := Complex.digamma_sub_log_add_inv_two_mul_eq_integral hx'
  have h' := congrArg Complex.re h
  have hreal : ((2 * (x : ℂ))⁻¹).re = 1 / (2 * x) := by
    rw [show (2 * (x : ℂ))⁻¹ = (((2 * x : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; norm_num,
      Complex.ofReal_re, one_div]
  have hlog : (Complex.log (x : ℂ)).re = Real.log x := by
    rw [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hx.le]
  simp only [Complex.add_re, Complex.sub_re, hlog, hreal] at h'
  have e : psiR x - (Real.log x - 1 / (2 * x)) =
      ((-2 : ℂ) * ∫ t : ℝ in Ioi 0,
        (((Int.fract t - Int.fract t ^ 2) / 2 : ℝ) : ℂ) / ((x : ℂ) + t) ^ 3).re := by
    rw [← h']
    unfold psiR
    ring
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  have hb := real_stieltjes_bound hx 1
  have hn : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [hn]
  have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)
  have hconst : (2 : ℝ) * (1 / (8 * ((1 : ℕ) + 1 : ℝ) * x ^ 2)) =
      1 / (8 * x ^ 2) := by norm_num; ring
  simpa only [hconst] using hh

/-- Sum of the reciprocal increments in the digamma recurrence. -/
theorem closed_psi_shift {x : ℝ} (hx : 0 < x) (n : ℕ) :
    psiR (x + n) = psiR x + ∑ j ∈ Finset.range n, 1 / (x + j) := by
  have hreg : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h2 := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h2
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := congrArg Complex.re (Complex.digamma_apply_add_nat hreg n)
  have hs : ∀ j : ℕ, (((x : ℂ) + (j : ℂ))⁻¹).re = 1 / (x + j) := by
    intro j
    rw [show ((x : ℂ) + (j : ℂ))⁻¹ = (((x + j : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, one_div]
  change (Complex.digamma (((x + (n : ℝ) : ℝ)) : ℂ)).re = _
  push_cast
  simpa only [psiR, Complex.add_re, Complex.re_sum, hs] using h

private theorem psi_one : psiR 1 = -Real.eulerMascheroniConstant := by
  have h := (psiR_hasSum (x := 1) one_pos).tsum_eq
  have hz : (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (1 + n)) = fun _ => 0 := by
    funext n
    rw [add_comm (1 : ℝ), sub_self]
  rw [hz, tsum_zero] at h
  linarith

/-- Enclose Euler's constant using the one-term derivative of Stirling. -/
def closedEuler (k : ℕ) : ClosedInterval :=
  let n := 2 ^ min 10 (k / 2 + 1)
  let h := closedSum (fun j => 1 / (1 + (j : ℚ))) (n - 1)
  let correction : ℚ := 1 / (2 * (n : ℚ))
  let remainder : ℚ := 1 / (8 * (n : ℚ) ^ 2)
  ((ClosedInterval.point (h + correction)).sub (closedLogNat (k + 2) n)).add
    (ClosedInterval.symmetric 0 remainder)

theorem closedEuler_sound (k : ℕ) : (closedEuler k).Has Real.eulerMascheroniConstant := by
  let n : ℕ := 2 ^ min 10 (k / 2 + 1)
  have hn : 0 < n := by dsimp [n]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = n := by
    exact_mod_cast (show 1 + (n - 1 : ℕ) = n by omega)
  have hp := closed_psi_shift (x := 1) one_pos (n - 1)
  rw [h1, psi_one] at hp
  have he := closed_digamma_remainder hn'
  have herr : |Real.eulerMascheroniConstant -
      (∑ j ∈ Finset.range (n - 1), 1 / (1 + (j : ℝ)) + 1 / (2 * (n : ℝ)) -
        Real.log (n : ℝ))| ≤ 1 / (8 * (n : ℝ) ^ 2) := by
    rw [hp] at he
    rw [← abs_neg] at he
    convert he using 2 <;> ring
  let H := closedSum (fun j => 1 / (1 + (j : ℚ))) (n - 1)
  have hH : (H : ℝ) = ∑ j ∈ Finset.range (n - 1), 1 / (1 + (j : ℝ)) := by
    unfold H
    rw [closedSum_cast]
    push_cast
    rfl
  have hbase := ClosedInterval.has_sub
    (ClosedInterval.has_point (H + 1 / (2 * (n : ℚ))))
    (closedLogNat_sound hn (k + 2))
  have herr' : (ClosedInterval.symmetric 0 (1 / (8 * (n : ℚ) ^ 2))).Has
      (Real.eulerMascheroniConstant -
        (∑ j ∈ Finset.range (n - 1), 1 / (1 + (j : ℝ)) +
          ((1 / (2 * (n : ℚ)) : ℚ) : ℝ) - Real.log (n : ℝ))) := by
    apply ClosedInterval.has_symmetric
    push_cast
    simpa using herr
  have hh := ClosedInterval.has_add hbase herr'
  let hval := (∑ j ∈ Finset.range (n - 1), 1 / (1 + (j : ℝ))) +
    ((1 / (2 * (n : ℚ)) : ℚ) : ℝ) - Real.log (n : ℝ)
  have hh' : (closedEuler k).Has (hval + (Real.eulerMascheroniConstant - hval)) := by
    dsimp only [hval]
    simp only [Rat.cast_add, hH] at hh
    exact hh
  rw [show hval + (Real.eulerMascheroniConstant - hval) = Real.eulerMascheroniConstant by ring] at hh'
  exact hh'

private def twoPiLog (k : ℕ) : ClosedInterval :=
  ((closedLogRat k (2 * 3.14159265358979323846)).1,
    (closedLogRat k (2 * 3.14159265358979323847)).2)

private theorem twoPiLog_sound (k : ℕ) : (twoPiLog k).Has (Real.log (2 * Real.pi)) := by
  have hl := (closedLogRat_sound (q := 2 * 3.14159265358979323846) (by norm_num) k).1
  have hh := (closedLogRat_sound (q := 2 * 3.14159265358979323847) (by norm_num) k).2
  refine ⟨hl.trans (Real.log_le_log (by positivity) ?_), (Real.log_le_log (by positivity) ?_).trans hh⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by norm_num)
  · push_cast
    exact mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (by norm_num)

/-- Apply the log-Gamma recurrence before the carried positive-axis Stirling enclosure. -/
def closedLogGamma (k : ℕ) (q : ℚ) : ClosedInterval :=
  let n := k + 16
  let x := q + (n : ℚ)
  let l := (closedLogRat (k + 8) x).scale (x - 1 / 2)
  let constant := (twoPiLog (k + 8)).scale (1 / 2)
  let base := ((l.add (ClosedInterval.point (-x))).add constant).sub
    (closedLogRat (k + 8) (closedProduct q n))
  base.add (ClosedInterval.symmetric 0 (1 / (8 * x)))

theorem closedLogGamma_sound {q : ℚ} (hq : 0 < q) (k : ℕ) :
    (closedLogGamma k q).Has (Real.log (Real.Gamma (q : ℝ))) := by
  let n := k + 16
  let x := q + (n : ℚ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hmain := ClosedInterval.has_add
    (ClosedInterval.has_add
      (ClosedInterval.has_scale (closedLogRat_sound hx (k + 8)) (x - 1 / 2))
      (ClosedInterval.has_point (-x)))
    (ClosedInterval.has_scale (twoPiLog_sound (k + 8)) (1 / 2))
  have h := ClosedInterval.has_sub hmain (closedLogRat_sound (closedProduct_pos hq n) (k + 8))
  have hcast : (x : ℝ) = (q : ℝ) + (n : ℝ) := by dsimp [x]; push_cast; rfl
  have hshift := logGamma_shift hq n
  rw [← hcast] at hshift
  have he := closed_stirling_remainder hx'
  rw [hshift] at he
  let y := ((x - 1 / 2 : ℚ) : ℝ) * Real.log (x : ℝ) + ((-x : ℚ) : ℝ) +
    ((1 / 2 : ℚ) : ℝ) * Real.log (2 * Real.pi) - Real.log (closedProduct q n : ℝ)
  have er : (ClosedInterval.symmetric 0 (1 / (8 * x))).Has
      (Real.log (Real.Gamma (q : ℝ)) - y) := by
    apply ClosedInterval.has_symmetric
    dsimp [y]
    push_cast
    convert he using 2 <;> ring
  have hh := ClosedInterval.has_add h er
  change ClosedInterval.Has _ (y + (Real.log (Real.Gamma (q : ℝ)) - y)) at hh
  rw [show y + (Real.log (Real.Gamma (q : ℝ)) - y) = Real.log (Real.Gamma (q : ℝ)) by ring] at hh
  exact hh

end CatalanCore.Uniform.Content.Generic.Eval

