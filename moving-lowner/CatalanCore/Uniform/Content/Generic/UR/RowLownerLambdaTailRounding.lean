module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaTail

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

private theorem lownerLambda_tent_le_distance (y : ℝ) (c : ℤ) :
    rowCtTent y ≤ |y - (c : ℝ)| := by
  have hf := Int.floor_le y
  have hfc := Int.lt_floor_add_one y
  by_cases hc : c ≤ ⌊y⌋
  · have hc' : (c : ℝ) ≤ (⌊y⌋ : ℝ) := by exact_mod_cast hc
    rw [abs_of_nonneg (sub_nonneg.mpr (hc'.trans hf))]
    exact (min_le_left _ _).trans (by unfold Int.fract; linarith)
  · have hc' : (⌊y⌋ : ℝ) + 1 ≤ (c : ℝ) := by
      exact_mod_cast (show ⌊y⌋ + 1 ≤ c by omega)
    rw [abs_of_nonpos (sub_nonpos.mpr (hfc.le.trans hc'))]
    exact (min_le_right _ _).trans (by unfold Int.fract; linarith)

private theorem lownerLambda_tent_at_nearest (y : ℝ) :
    ∃ c : ℤ, rowCtTent y = |y - (c : ℝ)| := by
  unfold rowCtTent
  rcases le_total (Int.fract y) (1 - Int.fract y) with h | h
  · refine ⟨⌊y⌋, ?_⟩
    rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]
    rfl
  · refine ⟨⌊y⌋ + 1, ?_⟩
    push_cast
    rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr (Int.lt_floor_add_one y).le)]
    unfold Int.fract
    ring

theorem lownerLambda_tent_lipschitz (x y : ℝ) : |rowCtTent x - rowCtTent y| ≤ |x - y| := by
  have hdiff (v w : ℝ) : rowCtTent v - rowCtTent w ≤ |v - w| := by
    obtain ⟨c, hc⟩ := lownerLambda_tent_at_nearest w
    have h := lownerLambda_tent_le_distance v c
    rw [show v - (c : ℝ) = (v - w) + (w - (c : ℝ)) by ring] at h
    have e := h.trans (abs_add_le (v - w) (w - (c : ℝ)))
    linarith
  have h := hdiff y x
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, hdiff x y⟩

theorem lownerLambda_tent_exact (m p : ℕ) (hp : 0 < p) :
    (p : ℝ) * rowCtTent ((m : ℝ) / p) = (min (m % p) (p - m % p) : ℕ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ht (z : ℝ) : (p : ℝ) * (z / p) = z := by field_simp
  unfold rowCtTent
  rw [Int.fract_div_natCast_eq_div_natCast_mod, mul_min_of_nonneg _ _ hp'.le, mul_sub, mul_one]
  simp only [ht, Nat.cast_min, Nat.cast_sub (Nat.mod_lt m hp).le]

/-- Rounding the manufactured extra count changes the tail weight by at most
the absolute rounding error in that count. -/
theorem lownerLambda_tent_tail_rounding {y : ℝ} (m p : ℕ) (hp : 0 < p) :
    |(p : ℝ) * rowCtTent (y / p) - ((min (m % p) (p - m % p) : ℕ) : ℝ)| ≤ |y - (m : ℝ)| := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← lownerLambda_tent_exact m p hp, ← mul_sub, abs_mul, abs_of_pos hp']
  apply le_trans (mul_le_mul_of_nonneg_left (lownerLambda_tent_lipschitz _ _) hp'.le)
  rw [← sub_div, abs_div, abs_of_pos hp']
  have he : (p : ℝ) * (|y - (m : ℝ)| / p) = |y - (m : ℝ)| := by field_simp
  exact he.le

end CatalanCore.Uniform.Content.Generic.UR
