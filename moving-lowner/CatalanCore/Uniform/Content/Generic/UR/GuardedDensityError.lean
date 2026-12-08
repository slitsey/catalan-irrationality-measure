module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
public import Mathlib.Algebra.Order.Group.MinMax

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

/-- Local absolute-error algebra; the structural proof supplies its operands. -/
theorem error_add {d₁ d₂ c₁ c₂ A B : ℝ}
    (h₁ : |d₁ - c₁| ≤ A) (h₂ : |d₂ - c₂| ≤ B) :
    |(d₁ + d₂) - (c₁ + c₂)| ≤ A + B := by
  calc
    |(d₁ + d₂) - (c₁ + c₂)| = |(d₁ - c₁) + (d₂ - c₂)| := by congr 1 <;> ring
    _ ≤ |d₁ - c₁| + |d₂ - c₂| := abs_add_le _ _
    _ ≤ A + B := add_le_add h₁ h₂

theorem error_scale {d c A s : ℝ} (h : |d - c| ≤ A) :
    |s * d - s * c| ≤ |s| * A := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg s)

theorem error_min {d₁ d₂ c₁ c₂ A B : ℝ}
    (h₁ : |d₁ - c₁| ≤ A) (h₂ : |d₂ - c₂| ≤ B) :
    |min d₁ d₂ - min c₁ c₂| ≤ max A B :=
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le_max h₁ h₂)

theorem error_max {d₁ d₂ c₁ c₂ A B : ℝ}
    (h₁ : |d₁ - c₁| ≤ A) (h₂ : |d₂ - c₂| ≤ B) :
    |max d₁ d₂ - max c₁ c₂| ≤ max A B :=
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max h₁ h₂)

/-- Stable choices include differing tie outcomes with equal leading payloads. -/
theorem error_choose {d₁ d₂ c₁ c₂ A B : ℝ} (gd gc : Bool)
    (h₁ : |d₁ - c₁| ≤ A) (h₂ : |d₂ - c₂| ≤ B)
    (hstable : gd = gc ∨ c₁ = c₂) :
    |(if gd then d₁ else d₂) - (if gc then c₁ else c₂)| ≤ max A B := by
  rcases hstable with heq | heq
  · subst gc
    cases gd
    · exact h₂.trans (le_max_right _ _)
    · exact h₁.trans (le_max_left _ _)
  · subst c₂
    cases gd <;> cases gc
    · exact h₂.trans (le_max_right _ _)
    · exact h₂.trans (le_max_right _ _)
    · exact h₁.trans (le_max_left _ _)
    · exact h₁.trans (le_max_left _ _)

theorem error_list_sum {α : Type} (xs : List α) (d c B : α → ℝ)
    (h : ∀ i ∈ xs, |d i - c i| ≤ B i) :
    |(xs.map d).sum - (xs.map c).sum| ≤ (xs.map B).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
      simpa only [List.map_cons, List.sum_cons] using
        error_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

/-- An error smaller than the leading margin preserves strict and weak decisions. -/
theorem comparison_stable {z e B : ℝ} (he : |e| ≤ B) (hz : B < |z|) :
    (0 < z + e ↔ 0 < z) ∧ (0 ≤ z + e ↔ 0 ≤ z) := by
  have hB : 0 ≤ B := (abs_nonneg e).trans he
  rcases abs_le.mp he with ⟨hel, heu⟩
  by_cases hpos : 0 < z
  · rw [abs_of_pos hpos] at hz
    have hsum : 0 < z + e := by linarith
    exact ⟨iff_of_true hsum hpos, iff_of_true hsum.le hpos.le⟩
  · have hnpos : z ≤ 0 := le_of_not_gt hpos
    rw [abs_of_nonpos hnpos] at hz
    have hneg : z < 0 := by linarith
    have hsum : z + e < 0 := by linarith
    exact ⟨iff_of_false (not_lt.mpr hsum.le) hpos,
      iff_of_false (not_le.mpr hsum) (not_le.mpr hneg)⟩

/-- Outside the prescribed guard tube the rescaled end error cannot change a decision. -/
theorem affine_comparison_stable {a s e B N p : ℝ} (hs : s ≠ 0)
    (he : |e| ≤ B) (hout : B / |s| < |p - N * (-a / s)|) :
    (0 < a * N + s * p + e ↔ 0 < a * N + s * p) ∧
      (0 ≤ a * N + s * p + e ↔ 0 ≤ a * N + s * p) := by
  have heq : a * N + s * p = s * (p - N * (-a / s)) := by
    field_simp
    <;> ring
  have hmargin : B < |a * N + s * p| := by
    rw [heq, abs_mul]
    simpa only [mul_comm] using (div_lt_iff₀ (abs_pos.mpr hs)).mp hout
  exact comparison_stable he hmargin

#print axioms error_choose
#print axioms error_list_sum

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
