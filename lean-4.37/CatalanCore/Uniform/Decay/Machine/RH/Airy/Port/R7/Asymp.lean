module

/- This project's own Airy asymptotics with explicit error bounds, used by the Riemann–Hilbert
decay proof. It is not copied from Tau Ceti. It builds on the Tau Ceti Airy declarations carried
in Port/TauCeti (see TAU-CETI.md). -/

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Gauss

/-!
# Airy asymptotics with explicit error bound

For `|arg z| ≤ π - δ`, `z ≠ 0`, and `ζ = (2/3) z^{3/2}`:
`Ai(z) = e^{-ζ} z^{-1/4} / (2 √π) · (1 + ε(z))`, `‖ε(z)‖ ≤ 16 / sin(δ/2)^4 / ‖ζ‖`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory
open scoped Real Topology

namespace AiryPort.R7

theorem sqrt_sq_cpow {z : ℂ} : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  have h := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
  rw [show (((2 : ℕ) : ℂ))⁻¹ = 1 / 2 by norm_num] at h
  exact h

theorem sqrt_re_ge {z : ℂ} (hz : z ≠ 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π)
    (harg : |z.arg| ≤ π - δ) :
    Real.sin (δ / 2) * ‖z ^ (1 / 2 : ℂ)‖ ≤ (z ^ (1 / 2 : ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.exp_re]
  have hre : (Complex.log z * (1 / 2 : ℂ)).re = Real.log ‖z‖ / 2 := by
    simp [Complex.log_re]; ring
  have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    simp [Complex.log_im]; ring
  rw [hre, him]
  have hcos : Real.sin (δ / 2) ≤ Real.cos (z.arg / 2) := by
    have h1 : Real.cos ((π - δ) / 2) ≤ Real.cos |z.arg / 2| := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      rw [abs_div, abs_two]; linarith
    rw [Real.cos_abs] at h1
    have h2 : (π - δ) / 2 = π / 2 - δ / 2 := by ring
    rw [h2, Real.cos_pi_div_two_sub] at h1
    exact h1
  rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le

theorem div_sqrt_identity {a : ℂ} (hre : 0 < a.re) :
    ((π : ℂ) / a) ^ (1 / 2 : ℂ) = (Real.sqrt π : ℂ) * a ^ (-(1 / 2) : ℂ) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at hre
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have harg : a.arg ≠ π := by
    intro h; rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]
  have h1 : (π : ℂ) / a = ((π : ℝ) : ℂ) * a⁻¹ := by rw [div_eq_mul_inv]
  have hne : ((π : ℝ) : ℂ) * a⁻¹ ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hπ.ne') (inv_ne_zero ha0)
  have hs : (Real.sqrt π : ℂ) = cexp ((Real.log π : ℂ) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hπ.le, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.2 hπ.ne'),
      ← Complex.ofReal_log hπ.le]
    push_cast; rfl
  rw [h1, Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero ha0, hs,
    ← Complex.exp_add, Complex.log_ofReal_mul hπ ( inv_ne_zero ha0), Complex.log_inv _ harg]
  congr 1
  push_cast
  ring

theorem real_ineq {p n s c : ℝ} (hc : 0 < c) (hs0 : 0 < s) (hs1 : s ≤ 1) (hn : 0 < n)
    (hp : s * n ≤ p) :
    16 / p ^ 3 * Real.sqrt (c / (p / 2)) ≤ 24 / (s ^ 4 * n ^ 3) * Real.sqrt (c / n) := by
  have hp0 : 0 < p := lt_of_lt_of_le (mul_pos hs0 hn) hp
  have h1 : Real.sqrt (c / (p / 2)) ≤ 3 / (2 * s) * Real.sqrt (c / n) := by
    rw [show c / (p / 2) = (2 * n / p) * (c / n) by field_simp]
    rw [Real.sqrt_mul (by positivity)]
    gcongr
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h2 : n / p ≤ 1 / s := by
      rw [div_le_div_iff₀ hp0 hs0]; nlinarith
    have h3 : 2 * n / p ≤ 2 / s := by
      calc 2 * n / p = 2 * (n / p) := by ring
        _ ≤ 2 * (1 / s) := by gcongr
        _ = 2 / s := by ring
    have h4 : 2 / s ≤ (3 / (2 * s)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hs0 (by positivity)]
      nlinarith
    exact h3.trans h4
  have h5 : 16 / p ^ 3 ≤ 16 / (s * n) ^ 3 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (by positivity) hp 3
  calc 16 / p ^ 3 * Real.sqrt (c / (p / 2))
      ≤ 16 / (s * n) ^ 3 * (3 / (2 * s) * Real.sqrt (c / n)) := by gcongr
    _ = 24 / (s ^ 4 * n ^ 3) * Real.sqrt (c / n) := by field_simp; ring

/-- **Airy asymptotics** with an explicit error bound, uniform in the sector
`|arg z| ≤ π - δ`. -/
theorem airy_asymp {z : ℂ} (hz : z ≠ 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π)
    (harg : |z.arg| ≤ π - δ) :
    ‖airyAi z / (cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) * z ^ (-(1 / 4) : ℂ) /
        (2 * (Real.sqrt π : ℂ))) - 1‖ ≤
      16 / Real.sin (δ / 2) ^ 4 / ‖(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)‖ := by
  set a : ℂ := z ^ (1 / 2 : ℂ) with ha_def
  have haz : a ^ 2 = z := sqrt_sq_cpow
  have hs0 : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs1 : Real.sin (δ / 2) ≤ 1 := Real.sin_le_one _
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at haz; simp at haz; exact hz haz.symm
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hre_ge := sqrt_re_ge hz hδ0 hδ harg
  have hre : 0 < a.re := lt_of_lt_of_le (mul_pos hs0 hn) hre_ge
  have hz32 : z ^ (3 / 2 : ℂ) = a ^ 3 := by
    rw [show (3 / 2 : ℂ) = ((3 : ℕ) : ℂ) * (1 / 2) by norm_num, Complex.cpow_nat_mul]
  have him' : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by simp [Complex.log_im]; ring
  have hzm : z ^ (-(1 / 4) : ℂ) = a ^ (-(1 / 2) : ℂ) := by
    rw [show (-(1 / 4) : ℂ) = (1 / 2) * (-(1 / 2)) by norm_num, Complex.cpow_mul]
    · rw [him']; linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    · rw [him']; linarith [Complex.arg_le_pi z, Real.pi_pos]
  have hG0 : ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2)) = ((π : ℂ) / a) ^ (1 / 2 : ℂ) := by
    simpa [neg_mul] using integral_gaussian_complex hre
  have hid := div_sqrt_identity hre
  have hAi := airy_line a hre
  rw [haz] at hAi
  rw [hz32, hzm]
  set G := ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3) with hG
  set G0 := ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2)) with hG0def
  have hbd := line_integral_bound hre
  rw [← hG, ← hG0def] at hbd
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsq : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG0ne : G0 ≠ 0 := by
    rw [hG0, hid]
    exact mul_ne_zero hsq (by rw [Complex.cpow_def_of_ne_zero ha0]; exact Complex.exp_ne_zero _)
  have hM : cexp (-((2 / 3 : ℂ) * a ^ 3)) * a ^ (-(1 / 2) : ℂ) / (2 * (Real.sqrt π : ℂ)) =
      cexp (-(2 / 3) * a ^ 3) / (2 * π) * G0 := by
    rw [hG0, hid]
    have : (π : ℂ) = (Real.sqrt π : ℂ) ^ 2 := by
      rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    rw [this]
    field_simp
  have hcne : cexp (-(2 / 3) * a ^ 3) / (2 * π) ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero hπ)
  rw [hM, hAi]
  have hrat : cexp (-(2 / 3) * a ^ 3) / (2 * π) * G /
      (cexp (-(2 / 3) * a ^ 3) / (2 * π) * G0) - 1 = (G - G0) / G0 := by
    field_simp
  rw [hrat, norm_div]
  have hN0 : ‖G0‖ = Real.sqrt (π / ‖a‖) := by
    rw [hG0, Complex.norm_cpow_of_ne_zero (div_ne_zero hπ ha0)]
    simp [Real.sqrt_eq_rpow, norm_div]
  have hN0pos : 0 < ‖G0‖ := norm_pos_iff.2 hG0ne
  have hζ : ‖(2 / 3 : ℂ) * a ^ 3‖ = 2 / 3 * ‖a‖ ^ 3 := by simp
  rw [hζ]
  rw [div_le_div_iff₀ hN0pos (by positivity)]
  have hfin := real_ineq (c := π) Real.pi_pos hs0 hs1 hn hre_ge
  rw [← hN0] at hfin
  calc ‖G - G0‖ * (2 / 3 * ‖a‖ ^ 3)
      ≤ (16 / a.re ^ 3 * Real.sqrt (π / (a.re / 2))) * (2 / 3 * ‖a‖ ^ 3) :=
        mul_le_mul_of_nonneg_right hbd (by positivity)
    _ ≤ (24 / (Real.sin (δ / 2) ^ 4 * ‖a‖ ^ 3) * ‖G0‖) * (2 / 3 * ‖a‖ ^ 3) :=
        mul_le_mul_of_nonneg_right hfin (by positivity)
    _ = 16 / Real.sin (δ / 2) ^ 4 * ‖G0‖ := by field_simp; ring

end AiryPort.R7
