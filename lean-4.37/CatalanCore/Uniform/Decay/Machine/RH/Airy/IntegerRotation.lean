module

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Rotation

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.AiryProof

open Complex Filter Topology Bornology Set AiryPort.R7

def angle (k : ℤ) : ℝ := k * (2 * Real.pi / 3)
def turn (k : ℤ) : ℂ := exp ((angle k : ℂ) * I)

theorem turn_norm (k : ℤ) : ‖turn k‖ = 1 := by
  simp [turn, Complex.norm_exp]

theorem turn_one : turn 1 = rot 1 := by
  have ht : 2 * Real.pi / 3 = 2 * (Real.pi / 3) := by ring
  apply Complex.ext <;>
    simp [turn, angle, rot, Complex.exp_re, Complex.exp_im, ht,
      Real.cos_two_mul, Real.sin_two_mul, Real.cos_pi_div_three, Real.sin_pi_div_three]
  <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem turn_neg (k : ℤ) : turn (-k) = (turn k)⁻¹ := by
  simp [turn, angle, Complex.exp_neg]

theorem turn_neg_one : turn (-1) = rot (-1) := by
  rw [show (-1 : ℤ) = -(1 : ℤ) by norm_num, turn_neg, turn_one]
  apply inv_eq_of_mul_eq_one_right
  exact rot_prod

theorem turn_add (k m : ℤ) : turn (k + m) = turn k * turn m := by
  simp only [turn, angle, Int.cast_add, add_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_add]

theorem turn_three : turn 3 = 1 := by
  unfold turn angle
  convert Complex.exp_two_pi_mul_I using 1 <;> congr 1 <;> push_cast <;> ring

theorem turn_neg_two : turn (-2) = rot 1 := by
  have h := turn_add (-2) 3
  norm_num only [show (-2 : ℤ) + 3 = 1 by norm_num] at h
  simpa [turn_three, turn_one] using h.symm

theorem turn_two : turn 2 = rot (-1) := by
  have h := turn_add (-1) 3
  norm_num only [show (-1 : ℤ) + 3 = 2 by norm_num] at h
  simpa [turn_three, turn_neg_one] using h

theorem integer_rotation_limits {l : Filter ℂ} (hl : l ≤ cobounded ℂ)
    (k : ℤ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (ha : ∀ᶠ z in l, |z.arg + angle k| ≤ Real.pi - δ) :
    Tendsto (fun z : ℂ => z ^ (1 / 4 : ℂ) * rotated (turn k) z *
      exp (((-1 : ℂ) ^ k) * phase z)) l (𝓝 ((I ^ k) * scale)) ∧
    Tendsto (fun z : ℂ => z ^ (-1 / 4 : ℂ) * deriv (rotated (turn k)) z *
      exp (((-1 : ℂ) ^ k) * phase z)) l (𝓝 (-(I ^ (3 * k)) * scale)) := by
  let c : ℂ := exp ((angle k : ℂ) * I * (1 / 4 : ℂ))
  have hc : c ≠ 0 := exp_ne_zero _
  have hz : ∀ᶠ z : ℂ in l, z ≠ 0 := by
    filter_upwards [hl (eventually_cobounded_le_norm 1)] with z hz
    intro h
    norm_num [h] at hz
  have hrot : ∀ᶠ z in l,
      log (turn k * z) = log z + (angle k : ℂ) * I := by
    filter_upwards [hz, ha] with z hz ha
    apply rotation_log hz rfl <;> linarith [(abs_le.mp ha).1, (abs_le.mp ha).2]
  have harg : ∀ᶠ z in l, |(turn k * z).arg| ≤ Real.pi - δ := by
    filter_upwards [hrot, ha] with z hrot ha
    have hh := congrArg Complex.im hrot
    have he : (turn k * z).arg = z.arg + angle k := by simpa [Complex.log_im] using hh
    rwa [he]
  have hp : ∀ᶠ z in l, (turn k * z) ^ (1 / 4 : ℂ) = c * z ^ (1 / 4 : ℂ) := by
    filter_upwards [hz, ha] with z hz ha
    exact rotation_cpow hz rfl
      (by linarith [(abs_le.mp ha).1]) (by linarith [(abs_le.mp ha).2]) _
  have hephase : exp ((angle k : ℂ) * I * (3 / 2 : ℂ)) = (-1 : ℂ) ^ k := by
    rw [← exp_pi_mul_I, ← exp_int_mul]
    congr 1
    simp only [angle, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast,
      Complex.ofReal_ofNat]
    ring
  have hs : ∀ᶠ z in l, phase (turn k * z) = (-1 : ℂ) ^ k * phase z := by
    filter_upwards [hz, ha] with z hz ha
    unfold phase
    rw [rotation_cpow (ν := turn k) (t := angle k) hz rfl
      (by linarith [(abs_le.mp ha).1]) (by linarith [(abs_le.mp ha).2])
      (3 / 2 : ℂ), hephase]
    ring
  have h := rotation_normalized hl (turn_norm k) hc hδ0 hδ harg hp hs
  have he0 : turn k / c = I ^ k := by
    rw [← exp_pi_div_two_mul_I, ← exp_int_mul]
    dsimp [turn, c]
    rw [← exp_sub]
    congr 1
    simp only [angle, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast,
      Complex.ofReal_ofNat]
    ring
  have he1 : turn k ^ 2 * c = I ^ (3 * k) := by
    rw [← exp_pi_div_two_mul_I, ← exp_int_mul]
    dsimp [turn, c]
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    unfold angle
    push_cast
    ring
  simpa only [he0, he1] using h

end CatalanCore.Uniform.Decay.Machine.RH.AiryProof
