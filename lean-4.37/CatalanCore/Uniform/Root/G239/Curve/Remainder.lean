module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

/-- A power difference bound on one closed disc. -/
theorem power_sub_bound {𝕜 : Type*} [NormedField 𝕜] (x z : 𝕜) (r : ℝ) (n : ℕ)
    (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ‖x ^ (n + 1) - z ^ (n + 1)‖ ≤
      ((n + 1 : ℕ) : ℝ) * r ^ n * ‖x - z‖ := by
  have hr : 0 ≤ r := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : x ^ (n + 1 + 1) - z ^ (n + 1 + 1) =
        x * (x ^ (n + 1) - z ^ (n + 1)) + z ^ (n + 1) * (x - z) := by ring
    rw [hid]
    calc
      ‖x * (x ^ (n + 1) - z ^ (n + 1)) + z ^ (n + 1) * (x - z)‖
          ≤ ‖x‖ * ‖x ^ (n + 1) - z ^ (n + 1)‖ + ‖z‖ ^ (n + 1) * ‖x - z‖ := by
            simpa only [norm_mul, norm_pow] using norm_add_le
              (x * (x ^ (n + 1) - z ^ (n + 1))) (z ^ (n + 1) * (x - z))
      _ ≤ r * (((n + 1 : ℕ) : ℝ) * r ^ n * ‖x - z‖) +
          r ^ (n + 1) * ‖x - z‖ := by gcongr
      _ = ((n + 1 + 1 : ℕ) : ℝ) * r ^ (n + 1) * ‖x - z‖ := by
        push_cast
        ring

/-- A quartic's nonlinear Taylor remainder has one uniform Lipschitz bound. -/
theorem quartic_remainder_sub_bound (C D E x z : ℂ) (r : ℝ)
    (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ‖(C * x ^ 2 + D * x ^ 3 + E * x ^ 4) -
        (C * z ^ 2 + D * z ^ 3 + E * z ^ 4)‖ ≤
      (2 * ‖C‖ * r + 3 * ‖D‖ * r ^ 2 + 4 * ‖E‖ * r ^ 3) * ‖x - z‖ := by
  have h2 := power_sub_bound x z r 1 hx hz
  have h3 := power_sub_bound x z r 2 hx hz
  have h4 := power_sub_bound x z r 3 hx hz
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, pow_one] at h2 h3 h4
  have hid : (C * x ^ 2 + D * x ^ 3 + E * x ^ 4) -
      (C * z ^ 2 + D * z ^ 3 + E * z ^ 4) =
      (C * (x ^ 2 - z ^ 2) + D * (x ^ 3 - z ^ 3)) + E * (x ^ 4 - z ^ 4) := by ring
  rw [hid]
  calc
    _ ≤ (‖C * (x ^ 2 - z ^ 2)‖ + ‖D * (x ^ 3 - z ^ 3)‖) +
        ‖E * (x ^ 4 - z ^ 4)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = (‖C‖ * ‖x ^ 2 - z ^ 2‖ + ‖D‖ * ‖x ^ 3 - z ^ 3‖) +
        ‖E‖ * ‖x ^ 4 - z ^ 4‖ := by simp only [norm_mul]
    _ ≤ (‖C‖ * (2 * r * ‖x - z‖) + ‖D‖ * (3 * r ^ 2 * ‖x - z‖)) +
        ‖E‖ * (4 * r ^ 3 * ‖x - z‖) := by gcongr
    _ = _ := by ring

#print axioms power_sub_bound
#print axioms quartic_remainder_sub_bound

end CatalanCore.Uniform.Root.G239.Curve
