module

public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

/-- A positive vanishing power beats any fixed exponential phase on a small fixed disc. -/
theorem exists_zero_decay_radius (b q : ℕ) (hb : 0 < b) (c M : ℝ) (hM : 0 < M) :
    ∃ T : ℝ, 0 < T ∧ T < M ∧ T ≤ 1 ∧
      (b : ℝ) * Real.log T + (q : ℝ) * Real.log (1 + T) + c < 0 := by
  let H : ℝ := -(c + (q : ℝ) * Real.log 2 + 1)
  let s : ℝ := min M (min 1 (Real.exp H))
  let T : ℝ := s / 2
  have hs : 0 < s := lt_min hM (lt_min zero_lt_one (Real.exp_pos _))
  have hT : 0 < T := half_pos hs
  have hTs : T < s := by dsimp [T]; linarith
  have hsM : s ≤ M := min_le_left _ _
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsE : s ≤ Real.exp H := (min_le_right _ _).trans (min_le_right _ _)
  have hT1 : T ≤ 1 := hTs.le.trans hs1
  have hlogT : Real.log T < H := by
    simpa only [Real.log_exp] using Real.log_lt_log hT (hTs.trans_le hsE)
  have hlog1 : Real.log (1 + T) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogneg : Real.log T ≤ 0 := Real.log_nonpos hT.le hT1
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbl : (b : ℝ) * Real.log T ≤ Real.log T := by nlinarith
  have hql := mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  refine ⟨T, hT, hTs.trans_le hsM, hT1, ?_⟩
  dsimp [H] at hlogT
  linarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
