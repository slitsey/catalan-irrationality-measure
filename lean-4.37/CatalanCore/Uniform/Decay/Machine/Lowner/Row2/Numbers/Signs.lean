module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers.Intervals

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers

open Set

theorem branch_negative {s : ℝ} (hs : s ∈ Icc (sLo : ℝ) sHi) : n (vFn s) s < 0 := by
  have hv := (v_interval hs).2
  have hl : (798 / 1000 : ℝ) ≤ s := by
    have h : (798 / 1000 : ℝ) ≤ sLo := by norm_num [sLo]
    exact h.trans hs.1
  have hu : s ≤ (799 / 1000 : ℝ) := by
    have h : (sHi : ℝ) ≤ 799 / 1000 := by norm_num [sHi]
    exact hs.2.trans h
  have hs0 : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 798 / 1000).trans hl
  have hp4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 798 / 1000) hl 4
  have hp3 := pow_le_pow_left₀ hs0 hu 3
  have hp2 := pow_le_pow_left₀ hs0 hu 2
  have hk := mul_le_mul_of_nonneg_left hp3 (show (0 : ℝ) ≤ k by norm_num [k, a, c, g])
  have hb := mul_le_mul_of_nonneg_left hp2 (show (0 : ℝ) ≤ b by norm_num [b, a, c, g])
  have hd := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ d by norm_num [d, a, c, g])
  have hnum : -(798 / 1000 : ℝ) ^ 4 + (k : ℝ) * (799 / 1000) ^ 3 +
      (b : ℝ) * (799 / 1000) ^ 2 + (d : ℝ) * (799 / 1000) + vHi < 0 := by
    norm_num [k, a, c, g, b, d, vHi]
  unfold n
  linarith

def shift1 : ℚ := -1 + 3 * c + 3 * c ^ 2 / 2 + c ^ 3 / 2 + g * (-1 + 2 * c + c ^ 2 / 2)
def shift2 : ℚ := -3 + 3 * c + g * (c - 2) + c ^ 2 / 2
def shift3 : ℚ := c - g - 3

theorem shift_identity (v t : ℝ) :
    n v (1 + t) = n v 1 + (shift1 : ℝ) * t + (shift2 : ℝ) * t ^ 2 +
      (shift3 : ℝ) * t ^ 3 - t ^ 4 := by
  norm_num [n, shift1, shift2, shift3, k, a, c, g, b, d]
  <;> ring

/-- The coefficient shortcut proves negativity on the entire right ray, hence
in particular at every critical point in (1,e). -/
theorem negative_right {v : ℝ} (hv : v ≤ (vHi : ℝ)) {t : ℝ} (ht : 1 ≤ t) : n v t < 0 := by
  have hbase : n v 1 < 0 := by
    have hn : n (vHi : ℝ) 1 < 0 := by norm_num [n, vHi, k, a, c, g, b, d]
    unfold n at hn ⊢
    norm_num only [one_pow, mul_one] at hn ⊢
    linarith
  have hs1 : (shift1 : ℝ) ≤ 0 := by norm_num [shift1, c, g]
  have hs2 : (shift2 : ℝ) ≤ 0 := by norm_num [shift2, c, g]
  have hs3 : (shift3 : ℝ) ≤ 0 := by norm_num [shift3, c, g]
  have hu : 0 ≤ t - 1 := sub_nonneg.mpr ht
  have h1 := mul_nonpos_of_nonpos_of_nonneg hs1 hu
  have h2 := mul_nonpos_of_nonpos_of_nonneg hs2 (pow_nonneg hu 2)
  have h3 := mul_nonpos_of_nonpos_of_nonneg hs3 (pow_nonneg hu 3)
  have h4 := pow_nonneg hu 4
  have hid := shift_identity v (t - 1)
  have he : 1 + (t - 1) = t := by ring
  rw [he] at hid
  linarith

def N2 (v : ℝ) : Prop :=
  ∀ t ∈ Ioo (1 : ℝ) e, deriv (n v) t = 0 → n v t < 0

theorem N2_of_box {s : ℝ} (hs : s ∈ Icc (sLo : ℝ) sHi) : N2 (vFn s) := by
  intro t ht _
  exact negative_right (v_interval hs).2 ht.1.le

#print axioms N2_of_box

end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers
