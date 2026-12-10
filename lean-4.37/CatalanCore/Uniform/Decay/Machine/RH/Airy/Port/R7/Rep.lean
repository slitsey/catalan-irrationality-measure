module

/- This project's own Airy asymptotics with explicit error bounds, used by the Riemann–Hilbert
decay proof. It is not copied from Tau Ceti. It builds on the Tau Ceti Airy declarations carried
in Port/TauCeti (see TAU-CETI.md). -/

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.TauCeti.Analysis.SpecialFunctions.Airy.Scorer
public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.TauCeti.Analysis.SpecialFunctions.Airy.Equation
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Airy function as a difference of rotated Scorer functions

`Ai(z) = (ν Hi(ν z) - ν̄ Hi(ν̄ z)) / (2 i)` for the primitive cube roots of unity `ν = e^{2πi/3}`,
`ν̄ = e^{-2πi/3}`. Both sides are entire solutions of Airy's equation with the same data at `0`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace AiryPort.R7

/-- The cube roots of unity `-1/2 ± i √3/2`; `σ = 1` gives `e^{2πi/3}`. -/
def rot (σ : ℝ) : ℂ := (-1 / 2 : ℂ) + (σ : ℂ) * ((Real.sqrt 3 : ℂ) / 2) * I

theorem sqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem rot_cube {σ : ℝ} (hσ : σ ^ 2 = 1) : rot σ ^ 3 = 1 := by
  have hs := sqrt3_sq
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have ht : ((σ : ℂ) * (Real.sqrt 3 : ℂ) * I) ^ 2 = -3 := by
    have : ((σ : ℂ) * (Real.sqrt 3 : ℂ) * I) ^ 2 = (σ : ℂ) ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 * I ^ 2 := by
      ring
    rw [this, hσ', hs, I_sq]; ring
  unfold rot
  linear_combination (1 / 8 : ℂ) * ((σ : ℂ) * (Real.sqrt 3 : ℂ) * I - 3) * ht

theorem rot_one_sub_rot_neg (σ : ℝ) :
    rot σ - rot (-σ) = (σ : ℂ) * (Real.sqrt 3 : ℂ) * I := by
  unfold rot; push_cast; ring

/-- The combination of rotated `Hi`'s. -/
def airyComb (z : ℂ) : ℂ :=
  (rot 1 * scorerHi (rot 1 * z) - rot (-1) * scorerHi (rot (-1) * z)) / (2 * I)

theorem differentiable_rotHi (ν : ℂ) : Differentiable ℂ (fun w => ν * scorerHi (ν * w)) := by
  fun_prop

theorem differentiable_airyComb : Differentiable ℂ airyComb := by
  unfold airyComb; fun_prop

theorem airyComb_ode (z : ℂ) : deriv^[2] airyComb z = z * airyComb z := by
  have h1 := scorerHi_rotation_ode (ν := rot 1) (rot_cube (by norm_num)) z
  have h2 := scorerHi_rotation_ode (ν := rot (-1)) (rot_cube (by norm_num)) z
  have hc1 : ContDiff ℂ 2 (fun w => rot 1 * scorerHi (rot 1 * w)) :=
    (differentiable_rotHi _).contDiff
  have hc2 : ContDiff ℂ 2 (fun w => rot (-1) * scorerHi (rot (-1) * w)) :=
    (differentiable_rotHi _).contDiff
  have hfun : airyComb = fun w => (2 * I)⁻¹ *
      ((fun w => rot 1 * scorerHi (rot 1 * w)) w - (fun w => rot (-1) * scorerHi (rot (-1) * w)) w) := by
    funext w; unfold airyComb; simp only [div_eq_inv_mul]
  rw [← iteratedDeriv_eq_iterate] at h1 h2 ⊢
  conv_lhs => rw [hfun]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hc1.contDiffAt hc2.contDiffAt, h1, h2]
  simp only [airyComb, div_eq_inv_mul]
  ring

theorem airyComb_zero : airyComb 0 = airyAi 0 := by
  have hG : Gamma (1 / 3) * Gamma (2 / 3) = 2 * π / (Real.sqrt 3 : ℂ) :=
    AiryPort.gammaThirdProduct
  have h30 : (Real.sqrt 3 : ℂ) ≠ 0 := by simp
  have h2' : Gamma (2 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiff := rot_one_sub_rot_neg 1
  unfold airyComb
  simp only [mul_zero, scorerHi_zero]
  rw [← sub_mul, hdiff, airyAi_zero]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hΓ : Gamma (1 / 3) = 2 * π / ((Real.sqrt 3 : ℂ) * Gamma (2 / 3)) := by
    rw [eq_div_iff (mul_ne_zero h30 h2')]
    field_simp at hG
    linear_combination hG
  rw [hΓ]
  push_cast
  field_simp

theorem deriv_airyComb_zero : deriv airyComb 0 = deriv airyAi 0 := by
  have hG : Gamma (1 / 3) * Gamma (2 / 3) = 2 * π / (Real.sqrt 3 : ℂ) :=
    AiryPort.gammaThirdProduct
  have h30 : (Real.sqrt 3 : ℂ) ≠ 0 := by simp
  have h1 : Gamma (1 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have h2' : Gamma (2 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hHi' : deriv scorerHi 0 = (3 : ℂ) ^ (-1 / 3 : ℂ) * Gamma (2 / 3) / π := by
    have := Nat.iterate_deriv_scorerHi_zero 1
    simp only [Function.iterate_one] at this
    rw [this]; norm_num
  have hrot : ∀ ν : ℂ, HasDerivAt (fun w => ν * scorerHi (ν * w))
      (ν * (deriv scorerHi (ν * 0) * (ν * 1))) 0 := fun ν =>
    (((differentiable_scorerHi (ν * 0)).hasDerivAt.comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).const_mul ν))).const_mul ν
  have hd : HasDerivAt airyComb
      ((rot 1 * (deriv scorerHi (rot 1 * 0) * (rot 1 * 1)) -
        rot (-1) * (deriv scorerHi (rot (-1) * 0) * (rot (-1) * 1))) / (2 * I)) 0 :=
    ((hrot (rot 1)).sub (hrot (rot (-1)))).div_const (2 * I)
  rw [hd.deriv, deriv_airyAi_zero]
  simp only [mul_zero, mul_one, hHi']
  have hs := sqrt3_sq
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hΓ : Gamma (1 / 3) = 2 * π / ((Real.sqrt 3 : ℂ) * Gamma (2 / 3)) := by
    rw [eq_div_iff (mul_ne_zero h30 h2')]
    field_simp at hG
    linear_combination hG
  have hr : rot 1 ^ 2 - rot (-1) ^ 2 = -((Real.sqrt 3 : ℂ) * I) := by
    have hsum : rot 1 + rot (-1) = -1 := by unfold rot; push_cast; ring
    calc rot 1 ^ 2 - rot (-1) ^ 2 = (rot 1 - rot (-1)) * (rot 1 + rot (-1)) := by ring
      _ = _ := by rw [rot_one_sub_rot_neg, hsum]; push_cast; ring
  have e : ∀ H : ℂ, (rot 1 * (H * rot 1) - rot (-1) * (H * rot (-1))) / (2 * I) =
      -(Real.sqrt 3 : ℂ) / 2 * H := by
    intro H
    have : rot 1 * (H * rot 1) - rot (-1) * (H * rot (-1)) = (rot 1 ^ 2 - rot (-1) ^ 2) * H := by
      ring
    rw [this, hr]; field_simp
  rw [e, hΓ]
  field_simp

end AiryPort.R7
