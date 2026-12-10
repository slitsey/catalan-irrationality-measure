module

/- This project's own Airy asymptotics with explicit error bounds, used by the Riemann–Hilbert
decay proof. It is not copied from Tau Ceti. It builds on the Tau Ceti Airy declarations carried
in Port/TauCeti (see TAU-CETI.md). -/

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Gauss1
public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Asymp

/-!
# Asymptotics of `Ai'` with explicit error bound
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory
open scoped Real Topology

namespace AiryPort.R7

theorem sqrt_ratio_le {p n s c : ℝ} (hc : 0 < c) (hs0 : 0 < s) (hs1 : s ≤ 1) (hn : 0 < n)
    (hp : s * n ≤ p) :
    Real.sqrt (c / (p / 2)) ≤ 3 / (2 * s) * Real.sqrt (c / n) := by
  have hp0 : 0 < p := lt_of_lt_of_le (mul_pos hs0 hn) hp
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

theorem T_bound {p n s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hn : 1 ≤ n) (hp : s * n ≤ p) :
    (n * (16 / p ^ 3) + 8 / 3 / p ^ 2 + 128 / (Real.sqrt p) ^ 7) * n ^ 2 ≤ 147 / s ^ 4 := by
  have hn0 : 0 < n := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (mul_pos hs0 hn0) hp
  have ht : n / p ≤ 1 / s := by rw [div_le_div_iff₀ hp0 hs0]; nlinarith
  have ht0 : 0 ≤ n / p := by positivity
  have hq0 : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have hqq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have hqs : s ≤ Real.sqrt p := by
    by_contra h
    push Not at h
    have := mul_self_lt_mul_self hq0.le h
    nlinarith
  have hq7 : s ^ 4 * n ^ 3 ≤ Real.sqrt p ^ 7 := by
    have h1 : s ^ 3 * n ^ 3 ≤ p ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hp 3
    calc s ^ 4 * n ^ 3 = s * (s ^ 3 * n ^ 3) := by ring
      _ ≤ Real.sqrt p * p ^ 3 := mul_le_mul hqs h1 (by positivity) hq0.le
      _ = Real.sqrt p * (Real.sqrt p ^ 2) ^ 3 := by rw [hqq]
      _ = Real.sqrt p ^ 7 := by ring
  have e1 : n * (16 / p ^ 3) * n ^ 2 = 16 * (n / p) ^ 3 := by field_simp
  have e2 : 8 / 3 / p ^ 2 * n ^ 2 = 8 / 3 * (n / p) ^ 2 := by field_simp
  have b1 : 16 * (n / p) ^ 3 ≤ 16 / s ^ 3 := by
    calc 16 * (n / p) ^ 3 ≤ 16 * (1 / s) ^ 3 := by gcongr
      _ = 16 / s ^ 3 := by field_simp
  have b2 : 8 / 3 * (n / p) ^ 2 ≤ 8 / 3 / s ^ 2 := by
    calc 8 / 3 * (n / p) ^ 2 ≤ 8 / 3 * (1 / s) ^ 2 := by gcongr
      _ = 8 / 3 / s ^ 2 := by field_simp
  have b3 : 128 / Real.sqrt p ^ 7 * n ^ 2 ≤ 128 / s ^ 4 := by
    calc 128 / Real.sqrt p ^ 7 * n ^ 2 ≤ 128 / (s ^ 4 * n ^ 3) * n ^ 2 := by
          gcongr
      _ = 128 / s ^ 4 / n := by field_simp
      _ ≤ 128 / s ^ 4 := by
          apply div_le_self (by positivity) hn
  calc (n * (16 / p ^ 3) + 8 / 3 / p ^ 2 + 128 / Real.sqrt p ^ 7) * n ^ 2
      = n * (16 / p ^ 3) * n ^ 2 + 8 / 3 / p ^ 2 * n ^ 2 + 128 / Real.sqrt p ^ 7 * n ^ 2 := by ring
    _ ≤ 16 / s ^ 3 + 8 / 3 / s ^ 2 + 128 / s ^ 4 := by rw [e1, e2]; linarith
    _ ≤ 147 / s ^ 4 := by
        have h1 : 16 / s ^ 3 ≤ 16 / s ^ 4 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
        have h2 : 8 / 3 / s ^ 2 ≤ 8 / 3 / s ^ 4 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
        have h3 : 16 / s ^ 4 + 8 / 3 / s ^ 4 + 128 / s ^ 4 = (16 + 8 / 3 + 128) / s ^ 4 := by ring
        have h4 : (16 + 8 / 3 + 128 : ℝ) / s ^ 4 ≤ 147 / s ^ 4 := by
          apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith

/-- **Asymptotics of `Ai'`** for `‖z‖ ≥ 1` in the sector `|arg z| ≤ π - δ`. -/
theorem airy_deriv_asymp {z : ℂ} (hz1 : 1 ≤ ‖z‖) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π)
    (harg : |z.arg| ≤ π - δ) :
    ‖deriv airyAi z / (-(cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) * z ^ (1 / 4 : ℂ) /
        (2 * (Real.sqrt π : ℂ)))) - 1‖ ≤
      147 / Real.sin (δ / 2) ^ 5 / ‖(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)‖ := by
  have hz : z ≠ 0 := by intro h; rw [h] at hz1; simp at hz1; linarith
  set a : ℂ := z ^ (1 / 2 : ℂ) with ha_def
  have haz : a ^ 2 = z := sqrt_sq_cpow
  have hs0 : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs1 : Real.sin (δ / 2) ≤ 1 := Real.sin_le_one _
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at haz; simp at haz; exact hz haz.symm
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hn1 : 1 ≤ ‖a‖ := by
    have h2 : ‖a‖ ^ 2 = ‖z‖ := by rw [← haz, norm_pow]
    nlinarith
  have hre_ge := sqrt_re_ge hz hδ0 hδ harg
  have hre : 0 < a.re := lt_of_lt_of_le (mul_pos hs0 hn) hre_ge
  have hz32 : z ^ (3 / 2 : ℂ) = a ^ 3 := by
    rw [show (3 / 2 : ℂ) = ((3 : ℕ) : ℂ) * (1 / 2) by norm_num, Complex.cpow_nat_mul]
  have him' : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by simp [Complex.log_im]; ring
  have hz4 : z ^ (1 / 4 : ℂ) = a ^ (1 / 2 : ℂ) := by
    rw [show (1 / 4 : ℂ) = (1 / 2) * (1 / 2) by norm_num, Complex.cpow_mul]
    · rw [him']; linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    · rw [him']; linarith [Complex.arg_le_pi z, Real.pi_pos]
  have hG0 : ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2)) = ((π : ℂ) / a) ^ (1 / 2 : ℂ) := by
    simpa [neg_mul] using integral_gaussian_complex hre
  have hid := div_sqrt_identity hre
  have hAi := airy_line1 a hre
  rw [haz] at hAi
  rw [hz32, hz4, hAi]
  set G1 := ∫ y : ℝ, (-a + (y : ℂ) * I) * cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3) with hG1
  set G0 := ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2)) with hG0def
  have hbd := line_integral1_bound hre
  rw [← hG1, ← hG0def] at hbd
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsq : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpow : a ^ (-(1 / 2) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero ha0]; exact Complex.exp_ne_zero _
  have hG0ne : G0 ≠ 0 := by
    rw [hG0, hid]; exact mul_ne_zero hsq hpow
  have hmul : a * a ^ (-(1 / 2) : ℂ) = a ^ (1 / 2 : ℂ) := by
    calc a * a ^ (-(1 / 2) : ℂ) = a ^ (1 : ℂ) * a ^ (-(1 / 2) : ℂ) := by rw [Complex.cpow_one]
      _ = a ^ ((1 : ℂ) + -(1 / 2)) := (Complex.cpow_add _ _ ha0).symm
      _ = a ^ (1 / 2 : ℂ) := by norm_num
  have hM : -(cexp (-((2 / 3 : ℂ) * a ^ 3)) * a ^ (1 / 2 : ℂ) / (2 * (Real.sqrt π : ℂ))) =
      cexp (-(2 / 3) * a ^ 3) / (2 * π) * (-a * G0) := by
    rw [hG0, hid, ← hmul]
    have : (π : ℂ) = (Real.sqrt π : ℂ) ^ 2 := by
      rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    rw [this]
    have e : cexp (-((2 / 3 : ℂ) * a ^ 3)) = cexp (-(2 / 3) * a ^ 3) := by congr 1; ring
    rw [e]
    field_simp
  have hcne : cexp (-(2 / 3) * a ^ 3) / (2 * π) ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero hπ)
  rw [hM]
  have hrat : cexp (-(2 / 3) * a ^ 3) / (2 * π) * G1 /
      (cexp (-(2 / 3) * a ^ 3) / (2 * π) * (-a * G0)) - 1 = -(G1 + a * G0) / (a * G0) := by
    field_simp
    ring
  rw [hrat, norm_div, norm_neg, norm_mul]
  have hN0 : ‖G0‖ = Real.sqrt (π / ‖a‖) := by
    rw [hG0, Complex.norm_cpow_of_ne_zero (div_ne_zero hπ ha0)]
    simp [Real.sqrt_eq_rpow]
  have hN0pos : 0 < ‖G0‖ := norm_pos_iff.2 hG0ne
  have hζ : ‖(2 / 3 : ℂ) * a ^ 3‖ = 2 / 3 * ‖a‖ ^ 3 := by simp
  rw [hζ]
  rw [div_le_div_iff₀ (mul_pos hn hN0pos) (by positivity)]
  have hS := sqrt_ratio_le (c := π) Real.pi_pos hs0 hs1 hn hre_ge
  rw [← hN0] at hS
  have hT := T_bound hs0 hs1 hn1 hre_ge
  set s := Real.sin (δ / 2) with hs
  set n := ‖a‖ with hn_def
  set T := (n * (16 / a.re ^ 3) + 8 / 3 / a.re ^ 2 + 128 / (Real.sqrt a.re) ^ 7) with hT_def
  have hT0 : 0 ≤ T := by positivity
  have h1 : ‖G1 + a * G0‖ ≤ T * (3 / (2 * s) * ‖G0‖) :=
    hbd.trans (mul_le_mul_of_nonneg_left hS hT0)
  calc ‖G1 + a * G0‖ * (2 / 3 * n ^ 3) ≤ T * (3 / (2 * s) * ‖G0‖) * (2 / 3 * n ^ 3) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (T * n ^ 2) * (n * ‖G0‖) / s := by field_simp
    _ ≤ (147 / s ^ 4) * (n * ‖G0‖) / s := by
        gcongr
    _ = 147 / s ^ 5 * (n * ‖G0‖) := by field_simp

end AiryPort.R7
