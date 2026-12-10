module

public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Exponential

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

open Filter Topology

private theorem degree_linear_le_exp (n : ℕ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, C * ((n * j : ℕ) + 1 : ℝ) ≤ Real.exp (ε * j) := by
  filter_upwards [eventually_linear_le_exp (C * (n + 1)) ε (by positivity) hε] with j hj
  apply le_trans _ hj
  have hn : (0 : ℝ) ≤ n := by positivity
  have hj0 : (0 : ℝ) ≤ j := by positivity
  push_cast
  nlinarith

/-- The interpolation losses, except n*delta, are subquadratic. -/
theorem eventually_interpolation_cost (n : ℕ) (a b δ A ε : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      ((n * j : ℕ) + 1 : ℝ) *
        (((n * j : ℕ) + 1 : ℝ) * ((2 : ℝ) ^ (n * j) * Real.exp (A * (j : ℝ) ^ 2)) *
          (a * ((n * j : ℕ) + 1 : ℝ)) ^ (n * j)) *
        ((b * ((n * j : ℕ) + 1 : ℝ)) / Real.exp (-δ * j)) ^ (n * j) ≤
        Real.exp ((A + n * δ + ε) * (j : ℝ) ^ 2) := by
  let η := ε / (2 * (n + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [degree_linear_le_exp n 1 η (by norm_num) hη,
    degree_linear_le_exp n (2 * a) η (by positivity) hη,
    degree_linear_le_exp n b η hb hη, eventually_ge_atTop (1 : ℕ)] with j h0 h1 h2 hj1
  let m := n * j
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hm : (m : ℝ) = n * (j : ℝ) := by simp [m]
  have h0' : (m : ℝ) + 1 ≤ Real.exp (η * j) := by simpa [m] using h0
  have h1' : 2 * a * ((m : ℝ) + 1) ≤ Real.exp (η * j) := by simpa [m] using h1
  have h2' : b * ((m : ℝ) + 1) / Real.exp (-δ * j) ≤ Real.exp ((η + δ) * j) := by
    calc
      b * ((m : ℝ) + 1) / Real.exp (-δ * j) ≤ Real.exp (η * j) / Real.exp (-δ * j) :=
        div_le_div_of_nonneg_right (by simpa [m] using h2) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_sub]; congr 1; ring
  have hp0 := pow_le_exp_mul ((m : ℝ) + 1) (η * j) (by positivity) h0' 2
  norm_num only [Nat.cast_ofNat] at hp0
  have hp1 := pow_le_exp_mul (2 * a * ((m : ℝ) + 1)) (η * j) (by positivity) h1' m
  have hp2 := pow_le_exp_mul (b * ((m : ℝ) + 1) / Real.exp (-δ * j))
    ((η + δ) * j) (by positivity) h2' m
  have heη : 2 * η * (n + 1) = ε := by dsimp [η]; field_simp
  change ((m : ℝ) + 1) * (((m : ℝ) + 1) * (2 ^ m * Real.exp (A * (j : ℝ) ^ 2)) *
      (a * ((m : ℝ) + 1)) ^ m) *
      (b * ((m : ℝ) + 1) / Real.exp (-δ * j)) ^ m ≤ _
  calc
    _ = ((m : ℝ) + 1) ^ 2 * Real.exp (A * (j : ℝ) ^ 2) *
        (2 * a * ((m : ℝ) + 1)) ^ m *
        (b * ((m : ℝ) + 1) / Real.exp (-δ * j)) ^ m := by simp only [mul_pow]; ring
    _ ≤ Real.exp (η * j * 2) * Real.exp (A * (j : ℝ) ^ 2) *
        Real.exp (η * j * m) * Real.exp ((η + δ) * j * m) := by
      gcongr
    _ = Real.exp (η * j * 2 + A * (j : ℝ) ^ 2 + η * j * m + (η + δ) * j * m) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [hm]
      have hj : (0 : ℝ) ≤ j := by positivity
      have he := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ (j : ℝ) ^ 2 by nlinarith) hη.le
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) (sq_nonneg (j : ℝ))]

end CatalanCore.Uniform.Decay.Machine.RH.Hard

