module

public import CatalanCore.Uniform.Decay.Machine.Eval.Elementary
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!# DF05 pw-assemble: a `π` ball at the working precision (Machin on ev-core balls)

`π = 4 (4 arctan (1/5) - arctan (1/239))` (Mathlib's `four_mul_arctan_inv_5_sub_arctan_inv_239`), with each
arctangent a ball from `FBall.atan?` (two certified logarithms), so the ball is as sharp as the logarithm
settings `(k, N)`. If a logarithm abstains the 20-digit ball of `Real.pi_gt_d20`/`Real.pi_lt_d20` is used
(about 66 bits): the result is always sound. The scale is the odd `scaleOf`, no literal is a power of two.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Complex

/-- The 20-digit fallback ball (bounds `pi_gt_d20`, `pi_lt_d20`, half-width `5 / 10^21`). -/
def piBall20 (S : ℕ) : FBall :=
  ⟨((3141592653589793238465 : ℚ) / 10 ^ 21 * (S : ℚ)).floor, 0,
    ⌈(S : ℚ) / (2 * 10 ^ 20)⌉₊ + 2⟩

theorem piBall20_sound {S : ℕ} (hS : 0 < S) : (piBall20 S).Contains S (Real.pi : ℂ) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  set c : ℚ := (3141592653589793238465 : ℚ) / 10 ^ 21 with hc
  set f : ℤ := (c * (S : ℚ)).floor with hf
  have h1 : (f : ℚ) ≤ c * S := Int.floor_le _
  have h2 : c * S < f + 1 := Int.lt_floor_add_one _
  have h1' : (f : ℝ) ≤ (c : ℝ) * S := by exact_mod_cast h1
  have h2' : (c : ℝ) * S < f + 1 := by exact_mod_cast h2
  have hc' : (c : ℝ) = 3141592653589793238465 / 10 ^ 21 := by rw [hc]; push_cast; norm_num
  have hr : (S : ℝ) / (2 * 10 ^ 20) ≤ (⌈(S : ℚ) / (2 * 10 ^ 20)⌉₊ : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil ((S : ℚ) / (2 * 10 ^ 20)))
    push_cast at this
    exact this
  unfold FBall.Contains FBall.cen piBall20
  simp only [Int.cast_zero, zero_div]
  rw [← hf]
  have e : (Real.pi : ℂ) - ⟨(f : ℝ) / S, 0⟩ = ((Real.pi - (f : ℝ) / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  push_cast
  have hU : Real.pi * S < 3.14159265358979323847 * S := mul_lt_mul_of_pos_right hhi hS'
  have hL : 3.14159265358979323846 * (S : ℝ) < Real.pi * S := mul_lt_mul_of_pos_right hlo hS'
  have hA : Real.pi * S - f ≤ (⌈(S : ℚ) / (2 * 10 ^ 20)⌉₊ + 2 : ℝ) := by
    rw [hc'] at h2'; norm_num at hU hL h2' hr ⊢; linarith
  have hB : (f : ℝ) - Real.pi * S ≤ (⌈(S : ℚ) / (2 * 10 ^ 20)⌉₊ + 2 : ℝ) := by
    rw [hc'] at h1'; norm_num at hU hL h1' hr ⊢; linarith
  have e2 : Real.pi - (f : ℝ) / S = (Real.pi * S - f) / S := by field_simp
  rw [e2, abs_div, abs_of_pos hS']
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, hA⟩) hS'.le

theorem catan_real (r : ℝ) : catan (r : ℂ) = (Real.arctan r : ℂ) := by
  rw [Complex.ofReal_arctan]
  apply catan_eq_arctan <;> simp

/-- The `π` ball: Machin's formula on `atan?` balls (`k`, `N` as in `Settings`), else the 20-digit ball. -/

def piBall (S k N : ℕ) : FBall :=
  match FBall.atan? S k N (FBall.ofFrac S 1 5), FBall.atan? S k N (FBall.ofFrac S 1 239) with
  | some a, some b => FBall.mulInt 4 (FBall.sub (FBall.mulInt 4 a) b)
  | _, _ => piBall20 S

theorem piBall_sound {S : ℕ} (hS : 0 < S) (k N : ℕ) : (piBall S k N).Contains S (Real.pi : ℂ) := by
  unfold piBall
  cases h1 : FBall.atan? S k N (FBall.ofFrac S 1 5) with
  | none => simpa using piBall20_sound hS
  | some a =>
    cases h2 : FBall.atan? S k N (FBall.ofFrac S 1 239) with
    | none => simpa using piBall20_sound hS
    | some b =>
      simp only
      obtain ⟨-, -, ha⟩ := FBall.atan?_sound hS (FBall.ofFrac_sound hS 1 (d := 5) (by norm_num)) h1
      obtain ⟨-, -, hb⟩ := FBall.atan?_sound hS (FBall.ofFrac_sound hS 1 (d := 239) (by norm_num)) h2
      have c5 : (((1 : ℤ) : ℂ) / ((5 : ℕ) : ℂ)) = (((5 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; simp
      have c239 : (((1 : ℤ) : ℂ) / ((239 : ℕ) : ℂ)) = (((239 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; simp
      rw [c5, catan_real] at ha
      rw [c239, catan_real] at hb
      have := FBall.mulInt_sound 4 (FBall.sub_sound (FBall.mulInt_sound 4 ha) hb)
      have e : ((4 : ℤ) : ℂ) * (((4 : ℤ) : ℂ) * (Real.arctan ((5 : ℝ)⁻¹) : ℂ) -
          (Real.arctan ((239 : ℝ)⁻¹) : ℂ)) = (Real.pi : ℂ) := by
        have m := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
        have m' : ((4 * Real.arctan 5⁻¹ - Real.arctan 239⁻¹ : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by
          rw [m]
        push_cast at m' ⊢
        linear_combination 4 * m'
      rwa [e] at this

end CatalanCore.Uniform.Decay.Machine.Eval
