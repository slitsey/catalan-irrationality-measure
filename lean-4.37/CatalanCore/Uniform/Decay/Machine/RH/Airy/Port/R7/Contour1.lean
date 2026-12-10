module

/- This project's own Airy asymptotics with explicit error bounds, used by the Riemann–Hilbert
decay proof. It is not copied from Tau Ceti. It builds on the Tau Ceti Airy declarations carried
in Port/TauCeti (see TAU-CETI.md). -/

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Contour
public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Rep1

/-!
# Contour representation of `Ai'`

Same as `R7.Contour`, for the kernel `s ↦ s exp(-s³/3 + z s)`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Real Topology

namespace AiryPort.R7

def kern1 (z s : ℂ) : ℂ := s * kern z s

theorem differentiable_kern1 (z : ℂ) : Differentiable ℂ (kern1 z) := by
  unfold kern1 kern; fun_prop

theorem exists_prim1 (z : ℂ) : ∃ E : ℂ → ℂ, ∀ s, HasDerivAt E (kern1 z s) s := by
  obtain ⟨E, hE⟩ := (differentiable_kern1 z).isExactOn_univ
  exact ⟨E, fun s => hE s (Set.mem_univ s)⟩

theorem seg_integral1 {z : ℂ} {E : ℂ → ℂ} (hE : ∀ s, HasDerivAt E (kern1 z s) s) (p v : ℂ)
    (a b : ℝ) :
    ∫ t in a..b, v * kern1 z (p + t * v) = E (p + b * v) - E (p + a * v) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => E (p + t * v)) (v * kern1 z (p + t * v)) t := by
    intro t
    have h1 : HasDerivAt (fun w : ℂ => p + w * v) v (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const v).const_add p
    have h2 := ((hE (p + t * v)).comp (t : ℂ) h1).comp_ofReal
    exact h2.congr_deriv (mul_comm _ _)
  refine integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ?_
  have hc : Continuous fun t : ℝ => v * kern1 z (p + t * v) := by unfold kern1 kern; fun_prop
  exact hc.intervalIntegrable _ _

theorem ray_tendsto1 {z : ℂ} {E : ℂ → ℂ} (hE : ∀ s, HasDerivAt E (kern1 z s) s) {ν : ℂ}
    (hν : ν ^ 3 = 1) :
    Tendsto (fun R : ℝ => E (ν * R) - E 0) atTop
      (𝓝 (π * (ν * (deriv scorerHi (ν * z) * (ν * 1))))) := by
  have hint : IntegrableOn (fun t : ℝ => ν ^ 2 * ((t : ℂ) ^ 1 *
      cexp (-(t : ℂ) ^ 3 / 3 + (ν * z) * t))) (Ioi 0) :=
    (Nat.integrableOn_pow_mul_cexp_neg_cube_div_three_add_mul 1 (ν * z)).const_mul (ν ^ 2)
  have hT := intervalIntegral_tendsto_integral_Ioi 0 hint (tendsto_id (α := ℝ) (x := atTop))
  have heq : ∀ R : ℝ, ∫ t in (0 : ℝ)..R, ν ^ 2 * ((t : ℂ) ^ 1 *
      cexp (-(t : ℂ) ^ 3 / 3 + (ν * z) * t)) = E (ν * R) - E 0 := by
    intro R
    have h1 : ∀ t : ℝ, ν ^ 2 * ((t : ℂ) ^ 1 * cexp (-(t : ℂ) ^ 3 / 3 + (ν * z) * t)) =
        ν * kern1 z (0 + t * ν) := by
      intro t
      unfold kern1 kern
      rw [zero_add]
      have : (t * ν : ℂ) ^ 3 = (t : ℂ) ^ 3 := by rw [mul_pow, hν, mul_one]
      have e : -(t * ν : ℂ) ^ 3 / 3 + z * (t * ν) = -(t : ℂ) ^ 3 / 3 + (ν * z) * t := by
        rw [this]; ring
      rw [e]; ring
    simp_rw [h1]
    rw [seg_integral1 hE 0 ν 0 R]
    simp [mul_comm]
  refine (hT.congr fun R => heq R).congr' ?_ |>.trans_eq ?_
  · exact Eventually.of_forall fun _ => rfl
  · have hd := Nat.iterate_deriv_scorerHi 1 (ν * z)
    rw [Function.iterate_one] at hd
    rw [hd, MeasureTheory.integral_const_mul]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp

theorem tendsto_bound1 (p b : ℝ) (hp : 0 < p) :
    Tendsto (fun R : ℝ => R * (2 * R * Real.exp (-(2 * p / 3) * R ^ 2 + b * R))) atTop (𝓝 0) := by
  have hg : Tendsto (fun R : ℝ => R * (2 * p / 3 * R - b - 3)) atTop atTop := by
    have h1 : Tendsto (fun R : ℝ => 2 * p / 3 * R - b - 3) atTop atTop :=
      (tendsto_lin (2 * p / 3) (-b - 3) (by positivity)).congr fun R => by ring
    exact tendsto_id.atTop_mul_atTop₀ h1
  have hexp : Tendsto (fun R : ℝ => Real.exp (-(R * (2 * p / 3 * R - b - 3)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)
  refine squeeze_zero' ?_ ?_ hexp
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have h1 : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
    have h2 : 2 ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
    have h3 : R * (2 * R) ≤ Real.exp (3 * R) := by
      calc R * (2 * R) = R * R * 2 := by ring
        _ ≤ Real.exp R * Real.exp R * Real.exp R := by gcongr
        _ = Real.exp (3 * R) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc R * (2 * R * Real.exp (-(2 * p / 3) * R ^ 2 + b * R))
        = (R * (2 * R)) * Real.exp (-(2 * p / 3) * R ^ 2 + b * R) := by ring
      _ ≤ Real.exp (3 * R) * Real.exp (-(2 * p / 3) * R ^ 2 + b * R) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (-(R * (2 * p / 3 * R - b - 3))) := by
          rw [← Real.exp_add]; congr 1; ring

theorem horiz_bound1 {z : ℂ} {p R h x : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R) (hx0 : -R / 2 ≤ x)
    (hx1 : x ≤ -p) (hh2 : h ^ 2 = 3 * R ^ 2 / 4) (hh : |h| ≤ R) :
    ‖kern1 z ((x : ℂ) + (h : ℂ) * I)‖ ≤
      2 * R * Real.exp (-(2 * p / 3) * R ^ 2 + 2 * ‖z‖ * R) := by
  unfold kern1
  rw [norm_mul]
  have hs : ‖(x : ℂ) + (h : ℂ) * I‖ ≤ 2 * R := by
    have := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + (h : ℂ) * I)
    have hre : ((x : ℂ) + (h : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (h : ℂ) * I).im = h := by simp
    rw [hre, him] at this
    have hxabs : |x| ≤ R / 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  exact mul_le_mul hs (horiz_bound hp hR hx0 hx1 hh2 hh) (norm_nonneg _) (by linarith)

theorem ray_to_line1 {z : ℂ} {E : ℂ → ℂ} (hE : ∀ s, HasDerivAt E (kern1 z s) s) {σ : ℝ}
    (hσ : σ ^ 2 = 1) {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun R : ℝ => E (rot σ * R) -
      E (-a + ((σ * R * Real.sqrt 3 / 2 + a.im : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set h : ℝ → ℝ := fun R => σ * R * Real.sqrt 3 / 2 with hh
  have hh2 : ∀ R, h R ^ 2 = 3 * R ^ 2 / 4 := by
    intro R; simp only [hh]
    have : (σ * R * Real.sqrt 3 / 2) ^ 2 = σ ^ 2 * R ^ 2 * Real.sqrt 3 ^ 2 / 4 := by ring
    rw [this, hσ, hs3]; ring
  have hhabs : ∀ R : ℝ, 0 ≤ R → |h R| ≤ R := by
    intro R hR
    by_contra hc
    push Not at hc
    nlinarith [sq_abs (h R), abs_nonneg (h R), hh2 R]
  have hbound : ∀ R : ℝ, 2 * a.re ≤ R →
      ‖E (rot σ * R) - E (-a + ((h R + a.im : ℝ) : ℂ) * I)‖ ≤
        R * (2 * R * Real.exp (-(2 * a.re / 3) * R ^ 2 + 2 * ‖z‖ * R)) := by
    intro R hR
    have hR0 : 0 ≤ R := by linarith
    have e1 : rot σ * R = (h R : ℂ) * I + ((-R / 2 : ℝ) : ℂ) * 1 := by
      apply Complex.ext <;> simp [rot, hh] <;> ring
    have e2 : -a + ((h R + a.im : ℝ) : ℂ) * I = (h R : ℂ) * I + ((-a.re : ℝ) : ℂ) * 1 := by
      apply Complex.ext <;> simp <;> ring
    rw [e1, e2, ← seg_integral1 hE ((h R : ℂ) * I) 1 (-a.re) (-R / 2)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * R * Real.exp (-(2 * a.re / 3) * R ^ 2 + 2 * ‖z‖ * R)) ?_).trans ?_
    · intro t ht
      rw [Set.uIoc_of_ge (by linarith)] at ht
      have := horiz_bound1 (z := z) (p := a.re) (R := R) (h := h R) (x := t) ha.le hR0
        (by linarith [ht.1]) (by linarith [ht.2]) (hh2 R) (hhabs R hR0)
      simpa [one_mul, add_comm] using this
    · have : |(-R / 2) - (-a.re)| ≤ R := by
        rw [abs_le]; constructor <;> linarith
      have hC : 0 ≤ 2 * R * Real.exp (-(2 * a.re / 3) * R ^ 2 + 2 * ‖z‖ * R) := by positivity
      calc 2 * R * Real.exp (-(2 * a.re / 3) * R ^ 2 + 2 * ‖z‖ * R) * |(-R / 2) - (-a.re)|
          ≤ 2 * R * Real.exp (-(2 * a.re / 3) * R ^ 2 + 2 * ‖z‖ * R) * R :=
            mul_le_mul_of_nonneg_left this hC
        _ = R * (2 * R * Real.exp (-(2 * a.re / 3) * R ^ 2 + 2 * ‖z‖ * R)) := by ring
  refine squeeze_zero_norm' ?_ (tendsto_bound1 a.re (2 * ‖z‖) ha)
  filter_upwards [eventually_ge_atTop (2 * a.re)] with R hR
  exact hbound R hR

theorem integrable_line1 {a : ℂ} (ha : 0 < a.re) :
    Integrable (fun y : ℝ => (-a + (y : ℂ) * I) *
      cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3)) := by
  have hA := integrable_line ha
  have hn : Integrable (fun y : ℝ => ‖a‖ * Real.exp (-a.re * y ^ 2) +
      ‖(y * Real.exp (-a.re * y ^ 2))‖) :=
    ((integrable_exp_neg_mul_sq ha).const_mul ‖a‖).add (integrable_mul_exp_neg_mul_sq ha).norm
  refine hn.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with y
  rw [norm_mul]
  have h1 : ‖cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3)‖ = Real.exp (-a.re * y ^ 2) := by
    rw [Complex.norm_exp]; congr 1
    simp [pow_succ, Complex.mul_re, Complex.mul_im]
  rw [h1]
  have h2 : ‖-a + (y : ℂ) * I‖ ≤ ‖a‖ + |y| := by
    calc ‖-a + (y : ℂ) * I‖ ≤ ‖-a‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = ‖a‖ + |y| := by simp
  calc ‖-a + (y : ℂ) * I‖ * Real.exp (-a.re * y ^ 2)
      ≤ (‖a‖ + |y|) * Real.exp (-a.re * y ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ‖a‖ * Real.exp (-a.re * y ^ 2) + ‖(y * Real.exp (-a.re * y ^ 2))‖ := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]; ring

/-- Line-integral formula for `Ai'`. -/
theorem airy_line1 (a : ℂ) (hre : 0 < a.re) :
    deriv airyAi (a ^ 2) = cexp (-(2 / 3) * a ^ 3) / (2 * π) *
      ∫ y : ℝ, (-a + (y : ℂ) * I) * cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3) := by
  set z := a ^ 2 with hz
  obtain ⟨E, hE⟩ := exists_prim1 z
  have hint : Integrable (fun y : ℝ => I * kern1 z (-a + y * I)) := by
    have := (integrable_line1 hre).const_mul (I * cexp (-(2 / 3) * a ^ 3))
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [hz, kern1, kern_line]; ring
  have hsq : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hsq' : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have h3 : 0 < Real.sqrt 3 / 2 := by positivity
  have hlo : Tendsto (fun R : ℝ => -1 * R * Real.sqrt 3 / 2 + a.im) atTop atBot :=
    (tendsto_lin_neg (-(Real.sqrt 3 / 2)) a.im (by linarith)).congr fun R => by ring
  have hhi : Tendsto (fun R : ℝ => 1 * R * Real.sqrt 3 / 2 + a.im) atTop atTop :=
    (tendsto_lin (Real.sqrt 3 / 2) a.im h3).congr fun R => by ring
  have hM := intervalIntegral_tendsto_integral hint hlo hhi
  have hM' : ∀ R : ℝ, ∫ y in (-1 * R * Real.sqrt 3 / 2 + a.im)..(1 * R * Real.sqrt 3 / 2 + a.im),
      I * kern1 z (-a + y * I) =
      E (-a + ((1 * R * Real.sqrt 3 / 2 + a.im : ℝ) : ℂ) * I) -
      E (-a + ((-1 * R * Real.sqrt 3 / 2 + a.im : ℝ) : ℂ) * I) := by
    intro R
    rw [seg_integral1 hE (-a) I]
  have D1 := ray_to_line1 hE hsq hre
  have D2 := ray_to_line1 hE hsq' hre
  have hsum := (D1.add hM).sub D2
  rw [zero_add, sub_zero] at hsum
  have T1 := ray_tendsto1 hE (ν := rot 1) (rot_cube hsq)
  have T2 := ray_tendsto1 hE (ν := rot (-1)) (rot_cube hsq')
  have hT := T1.sub T2
  have hsum' : Tendsto (fun R : ℝ => (E (rot 1 * R) - E 0) - (E (rot (-1) * R) - E 0)) atTop
      (𝓝 (∫ y : ℝ, I * kern1 z (-a + y * I))) := by
    refine hsum.congr fun R => ?_
    rw [hM' R]; ring
  have uniq := tendsto_nhds_unique hT hsum'
  have hL : (∫ y : ℝ, I * kern1 z (-a + y * I)) =
      I * cexp (-(2 / 3) * a ^ 3) *
        ∫ y : ℝ, (-a + (y : ℂ) * I) * cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3) := by
    have : ∀ y : ℝ, I * kern1 z (-a + y * I) = (I * cexp (-(2 / 3) * a ^ 3)) *
        ((-a + (y : ℂ) * I) * cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3)) := by
      intro y; simp only [hz, kern1, kern_line]; ring
    simp_rw [this]; exact MeasureTheory.integral_const_mul _ _
  rw [hL] at uniq
  rw [(hasDerivAt_airyAi_comb z).deriv]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp
  field_simp at uniq
  linear_combination uniq

end AiryPort.R7
