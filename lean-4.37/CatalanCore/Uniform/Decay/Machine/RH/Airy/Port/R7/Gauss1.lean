module

/- This project's own Airy asymptotics with explicit error bounds, used by the Riemann–Hilbert
decay proof. It is not copied from Tau Ceti. It builds on the Tau Ceti Airy declarations carried
in Port/TauCeti (see TAU-CETI.md). -/

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Contour1
public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Gauss

/-!
# Gaussian estimate for the line integral of `Ai'`

`∫ (-a + i y) exp(-a y² + i y³/3) dy = -a ∫ exp(-a y²) dy + O(…)`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped Real Topology

namespace AiryPort.R7

theorem fourth_bound {p : ℝ} (hp : 0 < p) (y : ℝ) :
    y ^ 4 * Real.exp (-(p * y ^ 2)) ≤ 8 / p ^ 2 * Real.exp (-(p / 2) * y ^ 2) := by
  set w := p / 2 * y ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have hexp := Real.pow_div_factorial_le_exp w hw0 2
  have h2 : w ^ 2 ≤ 2 * Real.exp w := by
    have : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [this] at hexp
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hexp]
  have hy4 : y ^ 4 = 4 * w ^ 2 / p ^ 2 := by
    rw [hw]; field_simp; ring
  have key : y ^ 4 * Real.exp (-w) ≤ 8 / p ^ 2 := by
    rw [hy4, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (pow_pos hp 2)]
    have h1 : w ^ 2 * Real.exp (-w) ≤ 2 := by
      calc w ^ 2 * Real.exp (-w) ≤ 2 * Real.exp w * Real.exp (-w) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 2 := by rw [mul_assoc, ← Real.exp_add]; simp
    nlinarith
  have e1 : -(p * y ^ 2) = -w + -w := by rw [hw]; ring
  have e2 : -(p / 2) * y ^ 2 = -w := by rw [hw]; ring
  rw [e1, e2, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right key (Real.exp_pos _).le

theorem seventh_bound {p : ℝ} (hp : 0 < p) (y : ℝ) :
    |y| ^ 7 * Real.exp (-(p * y ^ 2)) ≤
      384 / (Real.sqrt p) ^ 7 * Real.exp (-(p / 2) * y ^ 2) := by
  set q := Real.sqrt p with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hp
  have hqq : q ^ 2 = p := Real.sq_sqrt hp.le
  set v := q * |y| with hv
  have hv0 : 0 ≤ v := by positivity
  have hv2 : v ^ 2 = p * y ^ 2 := by rw [hv, mul_pow, hqq, sq_abs]
  have hbd : v ^ 7 * Real.exp (-(v ^ 2 / 2)) ≤ 384 := by
    by_cases h1 : v ≤ 1
    · have : v ^ 7 ≤ 1 := pow_le_one₀ hv0 h1
      have h2 : Real.exp (-(v ^ 2 / 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg v]
      nlinarith [Real.exp_pos (-(v ^ 2 / 2)), pow_nonneg hv0 7]
    · push Not at h1
      have hexp := Real.pow_div_factorial_le_exp (v ^ 2 / 2) (by positivity) 4
      have h4 : v ^ 8 ≤ 384 * Real.exp (v ^ 2 / 2) := by
        have : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [this] at hexp
        have h5 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).1 hexp
        nlinarith [h5]
      have h6 : v ^ 7 * Real.exp (-(v ^ 2 / 2)) ≤ 384 / v := by
        rw [le_div_iff₀ (by linarith)]
        calc v ^ 7 * Real.exp (-(v ^ 2 / 2)) * v = v ^ 8 * Real.exp (-(v ^ 2 / 2)) := by ring
          _ ≤ 384 * Real.exp (v ^ 2 / 2) * Real.exp (-(v ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
          _ = 384 := by rw [mul_assoc, ← Real.exp_add]; simp
      calc v ^ 7 * Real.exp (-(v ^ 2 / 2)) ≤ 384 / v := h6
        _ ≤ 384 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have e1 : -(p * y ^ 2) = -(v ^ 2 / 2) + -(v ^ 2 / 2) := by rw [hv2]; ring
  have e2 : -(p / 2) * y ^ 2 = -(v ^ 2 / 2) := by rw [hv2]; ring
  have hy7 : |y| ^ 7 = v ^ 7 / q ^ 7 := by rw [hv]; field_simp
  rw [e1, e2, Real.exp_add, hy7]
  calc v ^ 7 / q ^ 7 * (Real.exp (-(v ^ 2 / 2)) * Real.exp (-(v ^ 2 / 2)))
      = (v ^ 7 * Real.exp (-(v ^ 2 / 2))) / q ^ 7 * Real.exp (-(v ^ 2 / 2)) := by ring
    _ ≤ 384 / q ^ 7 * Real.exp (-(v ^ 2 / 2)) := by gcongr

theorem line_integral1_bound {a : ℂ} (hre : 0 < a.re) :
    ‖(∫ y : ℝ, (-a + (y : ℂ) * I) * cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3)) +
        a * ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2))‖ ≤
      (‖a‖ * (16 / a.re ^ 3) + 8 / 3 / a.re ^ 2 + 128 / (Real.sqrt a.re) ^ 7) *
        Real.sqrt (π / (a.re / 2)) := by
  set p := a.re with hp
  have hp0 : 0 < p := hre
  set S := Real.sqrt (π / (p / 2)) with hS
  let A : ℝ → ℂ := fun y => cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3)
  let B : ℝ → ℂ := fun y => cexp (-(a * (y : ℂ) ^ 2))
  let u : ℝ → ℂ := fun y => ((y ^ 3 / 3 : ℝ) : ℂ)
  let g : ℝ → ℂ := fun y => cexp (I * u y) - 1 - I * u y
  let h1 : ℝ → ℂ := fun y => (y : ℂ) * B y
  let h2 : ℝ → ℂ := fun y => (y : ℂ) * B y * u y
  let h3 : ℝ → ℂ := fun y => (y : ℂ) * B y * g y
  have hA : Integrable A := integrable_line hre
  have hB : Integrable B := by
    simpa [B, neg_mul] using integrable_cexp_neg_mul_sq hre
  have hA1 := integrable_line1 hre
  have hnormB : ∀ y : ℝ, ‖B y‖ = Real.exp (-(p * y ^ 2)) := by
    intro y
    simp only [B]; rw [Complex.norm_exp]; congr 1
    simp [pow_succ, Complex.mul_re, Complex.mul_im, hp]
  have hcexp : ∀ y : ℝ, A y = B y * cexp (I * u y) := by
    intro y
    simp only [A, B, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpt : ∀ y : ℝ, (-a + (y : ℂ) * I) * A y + a * B y =
      -a * (A y - B y) + I * h1 y - h2 y + I * h3 y := by
    intro y
    rw [hcexp y]; simp only [h1, h2, h3, g]
    linear_combination ((y : ℂ) * B y * u y) * I_sq
  have hb2 : ∀ y, ‖h2 y‖ ≤ 8 / 3 / p ^ 2 * Real.exp (-(p / 2) * y ^ 2) := by
    intro y
    simp only [h2, u]
    rw [norm_mul, norm_mul, hnormB, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h4 := fourth_bound hp0 y
    have : |y| * Real.exp (-(p * y ^ 2)) * |y ^ 3 / 3| = (y ^ 4 * Real.exp (-(p * y ^ 2))) / 3 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have : |y| * |y| ^ 3 = y ^ 4 := by
        calc |y| * |y| ^ 3 = |y| ^ 4 := by ring
          _ = y ^ 4 := Even.pow_abs ⟨2, rfl⟩ y
      calc _ = (|y| * |y| ^ 3) * Real.exp (-(p * y ^ 2)) / 3 := by ring
        _ = _ := by rw [this]
    rw [this]
    calc y ^ 4 * Real.exp (-(p * y ^ 2)) / 3 ≤ 8 / p ^ 2 * Real.exp (-(p / 2) * y ^ 2) / 3 := by
          gcongr
      _ = 8 / 3 / p ^ 2 * Real.exp (-(p / 2) * y ^ 2) := by ring
  have hb3 : ∀ y, ‖h3 y‖ ≤ 128 / (Real.sqrt p) ^ 7 * Real.exp (-(p / 2) * y ^ 2) := by
    intro y
    simp only [h3]
    rw [norm_mul, norm_mul, hnormB, Complex.norm_real, Real.norm_eq_abs]
    have hg := norm_expI_sub_le (y ^ 3 / 3)
    have h7 := seventh_bound hp0 y
    have e6 : 3 * (y ^ 3 / 3) ^ 2 = |y| ^ 6 / 3 := by
      rw [Even.pow_abs ⟨3, rfl⟩ y]; ring
    simp only [g, u] at *
    calc |y| * Real.exp (-(p * y ^ 2)) * ‖cexp (I * ((y ^ 3 / 3 : ℝ) : ℂ)) - 1 - I * ((y ^ 3 / 3 : ℝ) : ℂ)‖
        ≤ |y| * Real.exp (-(p * y ^ 2)) * (|y| ^ 6 / 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); rw [← e6]; exact hg
      _ = (|y| ^ 7 * Real.exp (-(p * y ^ 2))) / 3 := by ring
      _ ≤ (384 / (Real.sqrt p) ^ 7 * Real.exp (-(p / 2) * y ^ 2)) / 3 := by gcongr
      _ = 128 / (Real.sqrt p) ^ 7 * Real.exp (-(p / 2) * y ^ 2) := by ring
  have hgauss : Integrable (fun y : ℝ => Real.exp (-(p / 2) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity : 0 < p / 2)
  have hcont2 : Continuous h2 := by simp only [h2, u, B]; fun_prop
  have hcont3 : Continuous h3 := by simp only [h3, g, u, B]; fun_prop
  have hi2 : Integrable h2 :=
    (hgauss.const_mul (8 / 3 / p ^ 2)).mono' hcont2.aestronglyMeasurable (Eventually.of_forall hb2)
  have hi3 : Integrable h3 :=
    (hgauss.const_mul (128 / (Real.sqrt p) ^ 7)).mono' hcont3.aestronglyMeasurable
      (Eventually.of_forall hb3)
  have hi1 : Integrable h1 := by
    have hn : Integrable (fun y : ℝ => ‖(y * Real.exp (-p * y ^ 2))‖) :=
      (integrable_mul_exp_neg_mul_sq hre).norm
    refine hn.mono' (Continuous.aestronglyMeasurable (by simp only [h1, B]; fun_prop)) ?_
    filter_upwards with y
    simp only [h1]
    rw [norm_mul, hnormB, Complex.norm_real, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [neg_mul]
  have hodd : ∫ y, h1 y = 0 := by
    have h := integral_neg_eq_self h1 volume
    have hneg : ∀ y, h1 (-y) = - h1 y := by
      intro y
      simp only [h1, B]
      push_cast
      ring_nf
    simp_rw [hneg, integral_neg] at h
    linear_combination (-1 / 2 : ℂ) * h
  have hGint : (∫ y : ℝ, (-a + (y : ℂ) * I) * A y) + a * ∫ y, B y =
      -a * ((∫ y, A y) - ∫ y, B y) - (∫ y, h2 y) + I * ∫ y, h3 y := by
    rw [← integral_const_mul, ← integral_add hA1 (hB.const_mul a)]
    have : (fun y : ℝ => (-a + (y : ℂ) * I) * A y + a * B y) =
        fun y : ℝ => -a * (A y - B y) + I * h1 y - h2 y + I * h3 y := funext hpt
    have i1 : Integrable (fun y : ℝ => -a * (A y - B y)) := (hA.sub hB).const_mul _
    have i2 : Integrable (fun y : ℝ => I * h1 y) := hi1.const_mul _
    have i3 : Integrable (fun y : ℝ => I * h3 y) := hi3.const_mul _
    have i12 : Integrable (fun y : ℝ => -a * (A y - B y) + I * h1 y) := i1.add i2
    have i123 : Integrable (fun y : ℝ => -a * (A y - B y) + I * h1 y - h2 y) := i12.sub hi2
    rw [this, integral_add i123 i3, integral_sub i12 hi2,
      integral_add i1 i2, MeasureTheory.integral_const_mul (-a) (fun y => A y - B y),
      integral_sub hA hB, MeasureTheory.integral_const_mul I h1,
      MeasureTheory.integral_const_mul I h3, hodd]
    ring
  show ‖(∫ y : ℝ, (-a + (y : ℂ) * I) * A y) + a * ∫ y, B y‖ ≤ _
  rw [hGint]
  have hbd1 := line_integral_bound hre
  have hn2 : ‖∫ y, h2 y‖ ≤ 8 / 3 / p ^ 2 * S := by
    calc ‖∫ y, h2 y‖ ≤ ∫ y : ℝ, 8 / 3 / p ^ 2 * Real.exp (-(p / 2) * y ^ 2) :=
          norm_integral_le_of_norm_le (hgauss.const_mul _) (ae_of_all _ hb2)
      _ = 8 / 3 / p ^ 2 * S := by rw [integral_const_mul, integral_gaussian]
  have hn3 : ‖∫ y, h3 y‖ ≤ 128 / (Real.sqrt p) ^ 7 * S := by
    calc ‖∫ y, h3 y‖ ≤ ∫ y : ℝ, 128 / (Real.sqrt p) ^ 7 * Real.exp (-(p / 2) * y ^ 2) :=
          norm_integral_le_of_norm_le (hgauss.const_mul _) (ae_of_all _ hb3)
      _ = 128 / (Real.sqrt p) ^ 7 * S := by rw [integral_const_mul, integral_gaussian]
  calc ‖-a * ((∫ y, A y) - ∫ y, B y) - (∫ y, h2 y) + I * ∫ y, h3 y‖
      ≤ ‖-a * ((∫ y, A y) - ∫ y, B y)‖ + ‖∫ y, h2 y‖ + ‖I * ∫ y, h3 y‖ := by
        have n1 := norm_add_le (-a * ((∫ y, A y) - ∫ y, B y) - ∫ y, h2 y) (I * ∫ y, h3 y)
        have n2 := norm_sub_le (-a * ((∫ y, A y) - ∫ y, B y)) (∫ y, h2 y)
        linarith
    _ ≤ ‖a‖ * (16 / p ^ 3 * S) + 8 / 3 / p ^ 2 * S + 128 / (Real.sqrt p) ^ 7 * S := by
        have e1 : ‖-a * ((∫ y, A y) - ∫ y, B y)‖ ≤ ‖a‖ * (16 / p ^ 3 * S) := by
          rw [norm_mul, norm_neg]
          exact mul_le_mul_of_nonneg_left hbd1 (norm_nonneg _)
        have e3 : ‖I * ∫ y, h3 y‖ ≤ 128 / (Real.sqrt p) ^ 7 * S := by
          rw [norm_mul, Complex.norm_I, one_mul]; exact hn3
        linarith
    _ = _ := by ring

end AiryPort.R7
