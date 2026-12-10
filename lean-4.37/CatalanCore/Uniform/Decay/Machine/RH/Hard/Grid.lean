module

public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Arc

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

open Finset

/-- Equally spaced phases remain on the prescribed arc. -/
theorem grid_mem (θ ℓ : ℝ) (hℓ : 0 ≤ ℓ) (m i : ℕ) (hi : i ∈ range (m + 1)) :
    θ + ℓ / (m + 1) * i ∈ Set.Icc θ (θ + ℓ) := by
  have hi' : (i : ℝ) ≤ m + 1 := by exact_mod_cast (Nat.le_of_lt (mem_range.mp hi))
  have hden : (0 : ℝ) < m + 1 := by positivity
  constructor
  · have : 0 ≤ ℓ / (m + 1) * i := by positivity
    linarith
  · have h := mul_le_mul_of_nonneg_left hi' (div_nonneg hℓ hden.le)
    have he : ℓ / (m + 1) * (m + 1) = ℓ := by field_simp
    linarith

/-- A uniform lower separation for the grid on a short arc. -/
theorem grid_separation (θ ℓ : ℝ) (hℓ : 0 < ℓ) (hπ : ℓ ≤ Real.pi)
    (m i j : ℕ) (hi : i ∈ range (m + 1)) (hj : j ∈ range (m + 1)) (hne : i ≠ j) :
    (2 / Real.pi) * (ℓ / (m + 1)) ≤
      ‖Complex.exp ((θ + ℓ / (m + 1) * i) * Complex.I) -
        Complex.exp ((θ + ℓ / (m + 1) * j) * Complex.I)‖ := by
  have hden : (0 : ℝ) < m + 1 := by positivity
  have hu : 0 < ℓ / (m + 1) := div_pos hℓ hden
  have hi' : (i : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi))
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hj))
  have hd : 1 ≤ |(i : ℝ) - j| ∧ |(i : ℝ) - j| ≤ m := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      rw [abs_of_nonpos (by linarith : (i : ℝ) - j ≤ 0)]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    · have hji' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ i - j)]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  have he : |(θ + ℓ / (m + 1) * i) - (θ + ℓ / (m + 1) * j)| =
      ℓ / (m + 1) * |(i : ℝ) - j| := by
    rw [show (θ + ℓ / (m + 1) * i) - (θ + ℓ / (m + 1) * j) =
      ℓ / (m + 1) * ((i : ℝ) - j) by ring, abs_mul, abs_of_pos hu]
  have hupper : ℓ / (m + 1) * |(i : ℝ) - j| ≤ ℓ := by
    have hm := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ m + 1 by linarith) hu.le
    have heq : ℓ / (m + 1) * ((m : ℝ) + 1) = ℓ := by field_simp
    exact (mul_le_mul_of_nonneg_left hd.2 hu.le).trans (by linarith)
  have hc := chord_lower (θ + ℓ / (m + 1) * i) (θ + ℓ / (m + 1) * j)
    (by rw [he]; exact hupper.trans hπ)
  rw [he] at hc
  have hl := mul_le_mul_of_nonneg_left hd.1 hu.le
  have hp : 0 ≤ 2 / Real.pi := by positivity
  push_cast at hc
  exact (mul_le_mul_of_nonneg_left (by simpa using hl) hp).trans hc

end CatalanCore.Uniform.Decay.Machine.RH.Hard

