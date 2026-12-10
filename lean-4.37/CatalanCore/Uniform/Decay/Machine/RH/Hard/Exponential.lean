module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

open Filter Topology

/-- Exponential growth eventually dominates any fixed positive linear factor. -/
theorem eventually_linear_le_exp (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, C * ((j : ℝ) + 1) ≤ Real.exp (ε * j) := by
  have hseq : Tendsto (fun j : ℕ => C * ((j : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_mono (fun j : ℕ => by linarith : ∀ j : ℕ, (j : ℝ) ≤ (j : ℝ) + 1)
      tendsto_natCast_atTop_atTop).const_mul_atTop hC
  have hl := hseq.eventually (Real.isLittleO_log_id_atTop.def
    (by positivity : 0 < ε / (2 * C)))
  filter_upwards [hl, eventually_ge_atTop (1 : ℕ)] with j hj hj1
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hx : 0 < C * ((j : ℝ) + 1) := by positivity
  change ‖Real.log (C * ((j : ℝ) + 1))‖ ≤
    ε / (2 * C) * ‖C * ((j : ℝ) + 1)‖ at hj
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx] at hj
  have he : ε / (2 * C) * (C * ((j : ℝ) + 1)) = ε / 2 * ((j : ℝ) + 1) := by
    field_simp
  rw [he] at hj
  calc
    C * ((j : ℝ) + 1) = Real.exp (Real.log (C * ((j : ℝ) + 1))) := (Real.exp_log hx).symm
    _ ≤ Real.exp (ε * j) := by
      apply Real.exp_le_exp.mpr
      have hh := (le_abs_self (Real.log (C * ((j : ℝ) + 1)))).trans hj
      nlinarith

/-- Every affine error is absorbed by arbitrary positive quadratic slack. -/
theorem eventually_affine_le_quadratic (a b ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, a + b * j ≤ ε * (j : ℝ) ^ 2 := by
  have hn : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop ((|a| + |b|) / ε)),
    eventually_ge_atTop (1 : ℕ)] with j hj hj1
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have he : |a| + |b| ≤ ε * j := by simpa only [mul_comm] using (div_le_iff₀ hε).mp hj
  calc
    a + b * j ≤ |a| + |b| * j := add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_right (le_abs_self _) hj0)
    _ ≤ (|a| + |b|) * j := by nlinarith [abs_nonneg a]
    _ ≤ (ε * j) * j := mul_le_mul_of_nonneg_right he hj0
    _ = _ := by ring

/-- Absorb the fixed seed and linear errors in the exact chain formula. -/
theorem eventually_chain_le_exp (C A ε : ℝ) (N : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      C * Real.exp (A / 2 * ((j : ℝ) ^ 2 - j - ((N : ℝ) ^ 2 - N))) ≤
        Real.exp ((A / 2 + ε) * (j : ℝ) ^ 2) := by
  filter_upwards [eventually_affine_le_quadratic
    (Real.log C - A / 2 * ((N : ℝ) ^ 2 - N)) (-A / 2) ε hε] with j hj
  calc
    C * Real.exp (A / 2 * ((j : ℝ) ^ 2 - j - ((N : ℝ) ^ 2 - N))) =
        Real.exp (Real.log C + A / 2 * ((j : ℝ) ^ 2 - j - ((N : ℝ) ^ 2 - N))) := by
      rw [Real.exp_add, Real.exp_log hC]
    _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith

/-- Raise a nonnegative exponential estimate to a natural power. -/
theorem pow_le_exp_mul (x B : ℝ) (hx : 0 ≤ x) (h : x ≤ Real.exp B) (m : ℕ) :
    x ^ m ≤ Real.exp (B * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      x ^ (m + 1) = x ^ m * x := pow_succ _ _
      _ ≤ Real.exp (B * m) * Real.exp B := mul_le_mul ih h hx (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

end CatalanCore.Uniform.Decay.Machine.RH.Hard


