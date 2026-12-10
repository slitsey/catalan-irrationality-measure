module

/- This project's own Airy asymptotics with explicit error bounds, used by the Riemann–Hilbert
decay proof. It is not copied from Tau Ceti. It builds on the Tau Ceti Airy declarations carried
in Port/TauCeti (see TAU-CETI.md). -/

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Contour

/-!
# Gaussian estimate for the line integral

`∫ exp(-a y² + i y³/3) dy = ∫ exp(-a y²) dy + O(a_re⁻⁷ᐟ²)`: the cubic term is odd, so only the
remainder `e^{iu} - 1 - iu = O(u²)` contributes.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped Real Topology

namespace AiryPort.R7

theorem norm_expI_sub_le (u : ℝ) : ‖cexp (I * u) - 1 - I * u‖ ≤ 3 * u ^ 2 := by
  by_cases hu : |u| ≤ 1
  · have h1 : ‖I * (u : ℂ)‖ ≤ 1 := by simpa using hu
    have h := Complex.norm_exp_sub_one_sub_id_le h1
    have h2 : ‖I * (u : ℂ)‖ ^ 2 = u ^ 2 := by simp
    rw [h2] at h
    nlinarith [sq_nonneg u]
  · push Not at hu
    have h1 : ‖cexp (I * u)‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I u
    have h2 : ‖cexp (I * u) - 1 - I * u‖ ≤ 1 + 1 + |u| := by
      calc ‖cexp (I * u) - 1 - I * u‖ ≤ ‖cexp (I * u) - 1‖ + ‖I * (u : ℂ)‖ := norm_sub_le _ _
        _ ≤ (‖cexp (I * u)‖ + ‖(1 : ℂ)‖) + ‖I * (u : ℂ)‖ := by
          gcongr; exact norm_sub_le _ _
        _ = 1 + 1 + |u| := by rw [h1]; simp
    have h3 : |u| ≤ u ^ 2 := by
      rw [← sq_abs u]; nlinarith [abs_nonneg u]
    nlinarith

theorem sixth_bound {p : ℝ} (hp : 0 < p) (y : ℝ) :
    y ^ 6 * Real.exp (-(p * y ^ 2)) ≤ 48 / p ^ 3 * Real.exp (-(p / 2) * y ^ 2) := by
  set w := p / 2 * y ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have hexp := Real.pow_div_factorial_le_exp w hw0 3
  have h6 : w ^ 3 ≤ 6 * Real.exp w := by
    have : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [this] at hexp
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).1 hexp]
  have hy6 : y ^ 6 = 8 * w ^ 3 / p ^ 3 := by
    rw [hw]; field_simp; ring
  have key : y ^ 6 * Real.exp (-w) ≤ 48 / p ^ 3 := by
    rw [hy6, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (pow_pos hp 3)]
    have h1 : w ^ 3 * Real.exp (-w) ≤ 6 := by
      calc w ^ 3 * Real.exp (-w) ≤ 6 * Real.exp w * Real.exp (-w) :=
            mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
        _ = 6 := by rw [mul_assoc, ← Real.exp_add]; simp
    nlinarith
  have e1 : -(p * y ^ 2) = -w + -w := by rw [hw]; ring
  have e2 : -(p / 2) * y ^ 2 = -w := by rw [hw]; ring
  rw [e1, e2, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right key (Real.exp_pos _).le

theorem line_integral_bound {a : ℂ} (hre : 0 < a.re) :
    ‖(∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3)) -
        ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2))‖ ≤
      16 / a.re ^ 3 * Real.sqrt (π / (a.re / 2)) := by
  set p := a.re with hp
  have hp0 : 0 < p := hre
  let A : ℝ → ℂ := fun y => cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3)
  let B : ℝ → ℂ := fun y => cexp (-(a * (y : ℂ) ^ 2))
  let f1 : ℝ → ℂ := fun y =>
    B y * (cexp (I * ((y ^ 3 / 3 : ℝ) : ℂ)) - 1 - I * ((y ^ 3 / 3 : ℝ) : ℂ))
  let f2 : ℝ → ℂ := fun y => B y * (I * ((y ^ 3 / 3 : ℝ) : ℂ))
  have hA : Integrable A := integrable_line hre
  have hB : Integrable B := by
    simpa [B, neg_mul] using integrable_cexp_neg_mul_sq hre
  have hAB : ∀ y, A y - B y = f1 y + f2 y := by
    intro y
    have : A y = B y * cexp (I * ((y ^ 3 / 3 : ℝ) : ℂ)) := by
      simp only [A, B]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; simp only [f1, f2]; ring
  have hnormB : ∀ y : ℝ, ‖B y‖ = Real.exp (-(p * y ^ 2)) := by
    intro y
    simp only [B]; rw [Complex.norm_exp]; congr 1
    simp [pow_succ, Complex.mul_re, Complex.mul_im, hp]
  have hbd : ∀ y, ‖f1 y‖ ≤ 16 / p ^ 3 * Real.exp (-(p / 2) * y ^ 2) := by
    intro y
    simp only [f1]
    rw [norm_mul, hnormB]
    have h1 := norm_expI_sub_le (y ^ 3 / 3)
    have h2 : 3 * (y ^ 3 / 3) ^ 2 = y ^ 6 / 3 := by ring
    rw [h2] at h1
    have h3 := sixth_bound hp0 y
    calc Real.exp (-(p * y ^ 2)) * ‖cexp (I * ((y ^ 3 / 3 : ℝ) : ℂ)) - 1 - I * ((y ^ 3 / 3 : ℝ) : ℂ)‖
        ≤ Real.exp (-(p * y ^ 2)) * (y ^ 6 / 3) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (y ^ 6 * Real.exp (-(p * y ^ 2))) / 3 := by ring
      _ ≤ (48 / p ^ 3 * Real.exp (-(p / 2) * y ^ 2)) / 3 := by gcongr
      _ = 16 / p ^ 3 * Real.exp (-(p / 2) * y ^ 2) := by ring
  have hf1int : Integrable f1 := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < p / 2)).const_mul (16 / p ^ 3)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall hbd)
  have hf2int : Integrable f2 := by
    have := (hA.sub hB).sub hf1int
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]
    rw [hAB y]; ring
  have hodd : ∫ y, f2 y = 0 := by
    have h := integral_neg_eq_self f2 volume
    have hneg : ∀ y, f2 (-y) = - f2 y := by
      intro y
      simp only [f2, B]
      push_cast
      ring_nf
    simp_rw [hneg, integral_neg] at h
    linear_combination (-1 / 2 : ℂ) * h
  have hsplit : (∫ y, A y) - ∫ y, B y = ∫ y, f1 y := by
    rw [← integral_sub hA hB]
    have : (fun y => A y - B y) = fun y => f1 y + f2 y := funext hAB
    rw [this, integral_add hf1int hf2int, hodd, add_zero]
  show ‖(∫ y, A y) - ∫ y, B y‖ ≤ _
  rw [hsplit]
  calc ‖∫ y, f1 y‖ ≤ ∫ y : ℝ, 16 / p ^ 3 * Real.exp (-(p / 2) * y ^ 2) :=
        norm_integral_le_of_norm_le
          ((integrable_exp_neg_mul_sq (by positivity : 0 < p / 2)).const_mul (16 / p ^ 3))
          (ae_of_all _ hbd)
    _ = 16 / p ^ 3 * Real.sqrt (π / (p / 2)) := by
        rw [integral_const_mul, integral_gaussian]

end AiryPort.R7
