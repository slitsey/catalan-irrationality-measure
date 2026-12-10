module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex

def endScale (a : ℝ) : ℝ := ((3 / 2 : ℝ) * a) ^ (2 / 3 : ℝ)
def endMultiplier (right : Bool) (a : ℝ) : ℝ := if right then -endScale a else endScale a
def endLeading (right : Bool) (a : ℝ) : ℂ := if right then (a : ℂ) * I else (a : ℂ)

theorem endScale_pos {a : ℝ} (ha : 0 < a) : 0 < endScale a :=
  Real.rpow_pos_of_pos (mul_pos (by norm_num) ha) _

theorem endScale_three_halves {a : ℝ} (ha : 0 < a) :
    (endScale a : ℂ) ^ (3 / 2 : ℂ) = (3 / 2 : ℂ) * (a : ℂ) := by
  have hp : endScale a ^ (3 / 2 : ℝ) = (3 / 2 : ℝ) * a := by
    unfold endScale
    rw [← Real.rpow_mul (mul_pos (by norm_num) ha).le]
    norm_num
  calc (endScale a : ℂ) ^ (3 / 2 : ℂ) = ((endScale a ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
         simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
           (Complex.ofReal_cpow (endScale_pos ha).le (3 / 2)).symm
       _ = (3 / 2 : ℂ) * (a : ℂ) := by rw [hp]; push_cast; rfl

theorem endScale_cube {a : ℝ} (ha : 0 < a) :
    (endScale a : ℂ) ^ 3 = (9 / 4 : ℂ) * (a : ℂ) ^ 2 := by
  calc (endScale a : ℂ) ^ 3 = ((endScale a : ℂ) ^ (3 / 2 : ℂ)) ^ 2 := by
         rw [← Complex.cpow_mul_nat]
         norm_num
       _ = (9 / 4 : ℂ) * (a : ℂ) ^ 2 := by rw [endScale_three_halves ha]; ring

theorem endMultiplier_cube (right : Bool) {a : ℝ} (ha : 0 < a) :
    (endMultiplier right a : ℂ) ^ 3 = (9 / 4 : ℂ) * endLeading right a ^ 2 := by
  cases right
  · simpa [endMultiplier, endLeading] using endScale_cube ha
  · calc (endMultiplier true a : ℂ) ^ 3 = -(endScale a : ℂ) ^ 3 := by
           simp only [endMultiplier, ite_true, Complex.ofReal_neg]
           ring
         _ = (9 / 4 : ℂ) * endLeading true a ^ 2 := by
           rw [endScale_cube ha]
           simp [endLeading, mul_pow, Complex.I_sq] <;> ring

theorem endLeading_ne (right : Bool) {a : ℝ} (ha : 0 < a) : endLeading right a ≠ 0 := by
  cases right <;> simp [endLeading, ha.ne']

theorem endMultiplier_ne (right : Bool) {a : ℝ} (ha : 0 < a) : endMultiplier right a ≠ 0 := by
  cases right <;> simp [endMultiplier, (endScale_pos ha).ne']

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
