module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! The integer C04 entry price for a Cauchy determinant. -/
set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The all-prime debit from an entrywise denominator-height estimate. -/
def cauchyEntryPrice (A H n p dim : ℕ) : ℤ :=
  -((A * dim * Nat.log p (H * n) : ℕ) : ℤ)

theorem cauchyEntryPrice_bounds (A H R n p dim : ℕ)
    (hH : 0 < H) (hn : 0 < n) (hp : p.Prime) (hDim : dim ≤ R * n) :
    let w := cauchyEntryPrice A H n p dim
    w ≤ 0 ∧
      |(w : ℝ)| * Real.log p ≤
        ((A : ℝ) * R * (Real.log H / Real.log 2 + 1)) * ((n : ℝ) * Real.log ((n : ℝ) + 1)) ∧
      (H * n < p ^ 2 → |(w : ℝ)| ≤ ((A : ℝ) * R) * n) := by
  dsimp only
  have hw : cauchyEntryPrice A H n p dim ≤ 0 := neg_nonpos.mpr (Int.natCast_nonneg _)
  have hwAbs : |(cauchyEntryPrice A H n p dim : ℝ)| =
      (A : ℝ) * dim * (Nat.log p (H * n) : ℝ) := by
    rw [abs_of_nonpos (by exact_mod_cast hw)]
    simp [cauchyEntryPrice]
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hLogP : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  have h2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 2 ≤ n + 1 by omega)
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT : Real.log 2 ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by norm_num) h2
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hN0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hDimension : (dim : ℝ) ≤ (R : ℝ) * n := by exact_mod_cast hDim
  refine ⟨hw, ?_, ?_⟩
  · have hBase : (Nat.log p (H * n) : ℝ) * Real.log p ≤ Real.log (((H * n : ℕ) : ℝ)) :=
      (le_div_iff₀ hLogP).mp (Real.natLog_le_logb (H * n) p)
    have hHeight : Real.log (((H * n : ℕ) : ℝ)) ≤
        (Real.log H / Real.log 2 + 1) * Real.log ((n : ℝ) + 1) := by
      have hScale := mul_le_mul_of_nonneg_left hT
        (div_nonneg (Real.log_nonneg hH1) hLog2.le)
      rw [div_mul_cancel₀ _ hLog2.ne'] at hScale
      have hStep : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log hN0 (le_add_of_nonneg_right zero_le_one)
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hH.ne') hN0.ne', add_mul, one_mul]
      exact add_le_add hScale hStep
    have hNonneg : 0 ≤ (Real.log H / Real.log 2 + 1) * Real.log ((n : ℝ) + 1) := by
      exact mul_nonneg (by positivity) (hLog2.le.trans hT)
    rw [hwAbs, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hBase.trans hHeight) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDimension (Nat.cast_nonneg A))
        hNonneg).trans_eq (by ring))
  · intro hBulk
    have hDigit : Nat.log p (H * n) ≤ 1 :=
      Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.mul_ne_zero hH.ne' hn.ne') hBulk)
    rw [hwAbs]
    refine (mul_le_mul_of_nonneg_left (show (Nat.log p (H * n) : ℝ) ≤ 1 by exact_mod_cast hDigit)
      (by positivity)).trans ?_
    rw [mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left hDimension (Nat.cast_nonneg _)

end CatalanCore.Uniform.Content.Generic.UR
