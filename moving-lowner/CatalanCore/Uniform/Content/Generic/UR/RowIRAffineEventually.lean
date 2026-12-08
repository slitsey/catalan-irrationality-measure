module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Affine integer comparisons are lexicographic after the finite offset
bound. This is the cofinal guard of the certified IR orbit. -/
namespace CatalanCore.Uniform.Content.Generic.UR

def irIntLineAt (x : ℤ × ℤ) (n : ℕ) : ℤ :=
  x.1 * (n : ℤ) + x.2

def irIntLineLE (x y : ℤ × ℤ) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2

theorem ir_int_line_le_of_above_offsets (x y : ℤ × ℤ) {n : ℕ}
    (hn : (x.2 - y.2).natAbs < n) :
    irIntLineAt x n ≤ irIntLineAt y n ↔ irIntLineLE x y := by
  unfold irIntLineAt irIntLineLE
  have hp : (0 : ℤ) ≤ n := Int.natCast_nonneg _
  have hbound : -(n : ℤ) < x.2 - y.2 ∧ x.2 - y.2 < (n : ℤ) := by
    have h := Int.natCast_natAbs (x.2 - y.2)
    have hn' : ((x.2 - y.2).natAbs : ℤ) < n := by exact_mod_cast hn
    rw [h, abs_lt] at hn'
    exact hn'
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · have hs : (n : ℤ) ≤ (y.1 - x.1) * (n : ℤ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℤ) ≤ y.1 - x.1 by omega) hp
    have h : x.1 * (n : ℤ) + x.2 ≤ y.1 * (n : ℤ) + y.2 := by nlinarith [hbound.2]
    simp [hlt, h]
  · rw [heq]
    simp
  · have hs : (n : ℤ) ≤ (x.1 - y.1) * (n : ℤ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℤ) ≤ x.1 - y.1 by omega) hp
    have h : y.1 * (n : ℤ) + y.2 < x.1 * (n : ℤ) + x.2 := by nlinarith [hbound.1]
    simp [not_le_of_gt h, not_lt_of_gt hgt, ne_of_gt hgt]

theorem ir_int_line_eq_of_above_offsets (x y : ℤ × ℤ) {n : ℕ}
    (hn : (x.2 - y.2).natAbs < n) :
    irIntLineAt x n = irIntLineAt y n ↔ x = y := by
  have hn' : (y.2 - x.2).natAbs < n := by
    rw [show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg]
    exact hn
  constructor
  · intro he
    have hl := (ir_int_line_le_of_above_offsets x y hn).mp he.le
    have hr := (ir_int_line_le_of_above_offsets y x hn').mp he.ge
    unfold irIntLineLE at hl hr
    ext <;> omega
  · rintro rfl
    rfl

end CatalanCore.Uniform.Content.Generic.UR
