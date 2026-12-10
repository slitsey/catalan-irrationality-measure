module

/- This project's own Airy asymptotics with explicit error bounds, used by the Riemann–Hilbert
decay proof. It is not copied from Tau Ceti. It builds on the Tau Ceti Airy declarations carried
in Port/TauCeti (see TAU-CETI.md). -/

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Rep

/-!
# Contour representation of `Ai`

Using a primitive `E` of the entire kernel `s ↦ exp(-s³/3 + z s)` (Mathlib: entire functions have
primitives), contour deformation is the fundamental theorem of calculus, and the Scorer rays turn
into the vertical line through the saddle point `-a`, `a² = z`:
`Ai(z) = (e^{-(2/3)a³}/(2π)) ∫_ℝ exp(-a y² + i y³/3) dy`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Real Topology

namespace AiryPort.R7

/-- The kernel `s ↦ exp(-s³/3 + z s)`. -/
def kern (z s : ℂ) : ℂ := cexp (-s ^ 3 / 3 + z * s)

theorem continuous_kern (z : ℂ) : Continuous (kern z) := by unfold kern; fun_prop

theorem differentiable_kern (z : ℂ) : Differentiable ℂ (kern z) := by unfold kern; fun_prop

theorem exists_prim (z : ℂ) : ∃ E : ℂ → ℂ, ∀ s, HasDerivAt E (kern z s) s := by
  obtain ⟨E, hE⟩ := (differentiable_kern z).isExactOn_univ
  exact ⟨E, fun s => hE s (Set.mem_univ s)⟩

/-- Integral of the kernel along a line segment, by the fundamental theorem of calculus. -/
theorem seg_integral {z : ℂ} {E : ℂ → ℂ} (hE : ∀ s, HasDerivAt E (kern z s) s) (p v : ℂ)
    (a b : ℝ) :
    ∫ t in a..b, v * kern z (p + t * v) = E (p + b * v) - E (p + a * v) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => E (p + t * v)) (v * kern z (p + t * v)) t := by
    intro t
    have h1 : HasDerivAt (fun w : ℂ => p + w * v) v (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const v).const_add p
    have h2 := ((hE (p + t * v)).comp (t : ℂ) h1).comp_ofReal
    exact h2.congr_deriv (mul_comm _ _)
  refine integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ?_
  have hc : Continuous fun t : ℝ => v * kern z (p + t * v) := by unfold kern; fun_prop
  exact hc.intervalIntegrable _ _

/-- Rays: `E(νR) - E(0) → π ν Hi(ν z)`. -/
theorem ray_tendsto {z : ℂ} {E : ℂ → ℂ} (hE : ∀ s, HasDerivAt E (kern z s) s) {ν : ℂ}
    (hν : ν ^ 3 = 1) :
    Tendsto (fun R : ℝ => E (ν * R) - E 0) atTop (𝓝 (π * (ν * scorerHi (ν * z)))) := by
  have hint : IntegrableOn (fun t : ℝ => ν * cexp (-(t : ℂ) ^ 3 / 3 + (ν * z) * t)) (Ioi 0) :=
    (Complex.integrableOn_cexp_neg_cube_div_three_add_mul (ν * z)).const_mul ν
  have hT := intervalIntegral_tendsto_integral_Ioi 0 hint (tendsto_id (α := ℝ) (x := atTop))
  have heq : ∀ R : ℝ, ∫ t in (0 : ℝ)..R, ν * cexp (-(t : ℂ) ^ 3 / 3 + (ν * z) * t) =
      E (ν * R) - E 0 := by
    intro R
    have h1 : ∀ t : ℝ, ν * cexp (-(t : ℂ) ^ 3 / 3 + (ν * z) * t) =
        ν * kern z (0 + t * ν) := by
      intro t
      unfold kern
      rw [zero_add]
      congr 2
      have : (t * ν : ℂ) ^ 3 = (t : ℂ) ^ 3 := by rw [mul_pow, hν, mul_one]
      rw [this]; ring
    simp_rw [h1]
    rw [seg_integral hE 0 ν 0 R]
    simp [mul_comm]
  refine (hT.congr fun R => heq R).congr' ?_ |>.trans_eq ?_
  · exact Eventually.of_forall fun _ => rfl
  · rw [Complex.scorerHi_def, MeasureTheory.integral_const_mul]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp

theorem norm_kern (z s : ℂ) :
    ‖kern z s‖ = Real.exp (-(s.re ^ 3 - 3 * s.re * s.im ^ 2) / 3 + (z * s).re) := by
  unfold kern
  rw [Complex.norm_exp]
  congr 1
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

theorem horiz_bound {z : ℂ} {p R h x : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R) (hx0 : -R / 2 ≤ x)
    (hx1 : x ≤ -p) (hh2 : h ^ 2 = 3 * R ^ 2 / 4) (hh : |h| ≤ R) :
    ‖kern z ((x : ℂ) + (h : ℂ) * I)‖ ≤ Real.exp (-(2 * p / 3) * R ^ 2 + 2 * ‖z‖ * R) := by
  rw [norm_kern]
  apply Real.exp_le_exp.2
  have hre : ((x : ℂ) + (h : ℂ) * I).re = x := by simp
  have him : ((x : ℂ) + (h : ℂ) * I).im = h := by simp
  rw [hre, him]
  have hs : ‖(x : ℂ) + (h : ℂ) * I‖ ≤ 2 * R := by
    have := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + (h : ℂ) * I)
    rw [hre, him] at this
    have hxabs : |x| ≤ R / 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have hzs : (z * ((x : ℂ) + (h : ℂ) * I)).re ≤ ‖z‖ * (2 * R) := by
    calc (z * ((x : ℂ) + (h : ℂ) * I)).re ≤ ‖z * ((x : ℂ) + (h : ℂ) * I)‖ :=
          Complex.re_le_norm _
      _ = ‖z‖ * ‖(x : ℂ) + (h : ℂ) * I‖ := norm_mul _ _
      _ ≤ ‖z‖ * (2 * R) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  have hK : 2 * R ^ 2 / 3 ≤ 3 * R ^ 2 / 4 - x ^ 2 / 3 := by
    have : x ^ 2 ≤ R ^ 2 / 4 := by nlinarith
    linarith
  have hcub : -(x ^ 3 - 3 * x * h ^ 2) / 3 = x * (3 * R ^ 2 / 4 - x ^ 2 / 3) := by
    rw [hh2]; ring
  have hxK : x * (3 * R ^ 2 / 4 - x ^ 2 / 3) ≤ -p * (2 * R ^ 2 / 3) := by
    have h1 : x * (3 * R ^ 2 / 4 - x ^ 2 / 3) ≤ -p * (3 * R ^ 2 / 4 - x ^ 2 / 3) :=
      mul_le_mul_of_nonneg_right hx1 (by nlinarith [sq_nonneg R])
    have h2 : -p * (3 * R ^ 2 / 4 - x ^ 2 / 3) ≤ -p * (2 * R ^ 2 / 3) := by
      nlinarith
    linarith
  rw [hcub]
  nlinarith

theorem tendsto_bound (p b : ℝ) (hp : 0 < p) :
    Tendsto (fun R : ℝ => R * Real.exp (-(2 * p / 3) * R ^ 2 + b * R)) atTop (𝓝 0) := by
  have hg : Tendsto (fun R : ℝ => R * (2 * p / 3 * R - b - 1)) atTop atTop := by
    have h1 : Tendsto (fun R : ℝ => 2 * p / 3 * R - b - 1) atTop atTop := by
      have := (tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop (by positivity : 0 < 2 * p / 3)
      exact (tendsto_atTop_add_const_right _ (-b - 1) this).congr fun R => by simp only [id]; ring
    exact tendsto_id.atTop_mul_atTop₀ h1
  have hexp : Tendsto (fun R : ℝ => Real.exp (-(R * (2 * p / 3 * R - b - 1)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)
  refine squeeze_zero' ?_ ?_ hexp
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have h1 : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
    calc R * Real.exp (-(2 * p / 3) * R ^ 2 + b * R)
        ≤ Real.exp R * Real.exp (-(2 * p / 3) * R ^ 2 + b * R) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(R * (2 * p / 3 * R - b - 1))) := by
          rw [← Real.exp_add]; congr 1; ring

/-- The rays are joined to the vertical line `Re s = -Re a` by horizontal segments that
contribute nothing in the limit. -/
theorem ray_to_line {z : ℂ} {E : ℂ → ℂ} (hE : ∀ s, HasDerivAt E (kern z s) s) {σ : ℝ}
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
        R * Real.exp (-(2 * a.re / 3) * R ^ 2 + 2 * ‖z‖ * R) := by
    intro R hR
    have hR0 : 0 ≤ R := by linarith
    have e1 : rot σ * R = (h R : ℂ) * I + ((-R / 2 : ℝ) : ℂ) * 1 := by
      apply Complex.ext <;> simp [rot, hh] <;> ring
    have e2 : -a + ((h R + a.im : ℝ) : ℂ) * I = (h R : ℂ) * I + ((-a.re : ℝ) : ℂ) * 1 := by
      apply Complex.ext <;> simp <;> ring
    rw [e1, e2, ← seg_integral hE ((h R : ℂ) * I) 1 (-a.re) (-R / 2)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (-(2 * a.re / 3) * R ^ 2 +
      2 * ‖z‖ * R)) ?_).trans ?_
    · intro t ht
      rw [Set.uIoc_of_ge (by linarith)] at ht
      have := horiz_bound (z := z) (p := a.re) (R := R) (h := h R) (x := t) ha.le hR0
        (by linarith [ht.1]) (by linarith [ht.2]) (hh2 R) (hhabs R hR0)
      simpa [one_mul, add_comm] using this
    · have : |(-R / 2) - (-a.re)| ≤ R := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [Real.exp_pos (-(2 * a.re / 3) * R ^ 2 + 2 * ‖z‖ * R)]
  refine squeeze_zero_norm' ?_ (tendsto_bound a.re (2 * ‖z‖) ha)
  filter_upwards [eventually_ge_atTop (2 * a.re)] with R hR
  exact hbound R hR

theorem kern_line (a : ℂ) (y : ℝ) :
    kern (a ^ 2) (-a + y * I) =
      cexp (-(2 / 3) * a ^ 3) * cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3) := by
  unfold kern
  rw [← Complex.exp_add]
  congr 1
  linear_combination (a * (y : ℂ) ^ 2 - (y : ℂ) ^ 3 * I / 3) * I_sq

theorem integrable_line {a : ℂ} (ha : 0 < a.re) :
    Integrable (fun y : ℝ => cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3)) := by
  refine (integrable_exp_neg_mul_sq ha).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with y
  rw [Complex.norm_exp]
  apply le_of_eq
  congr 1
  simp [pow_succ, Complex.mul_re, Complex.mul_im]

theorem tendsto_lin (c d : ℝ) (hc : 0 < c) :
    Tendsto (fun R : ℝ => c * R + d) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hc)

theorem tendsto_lin_neg (c d : ℝ) (hc : c < 0) :
    Tendsto (fun R : ℝ => c * R + d) atTop atBot :=
  tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atTop_of_neg hc)

/-- **Exact line-integral formula** for `Ai`, `a² = z`, `Re a > 0`. -/
theorem airy_line (a : ℂ) (hre : 0 < a.re) :
    airyAi (a ^ 2) = cexp (-(2 / 3) * a ^ 3) / (2 * π) *
      ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3) := by
  set z := a ^ 2 with hz
  obtain ⟨E, hE⟩ := exists_prim z
  have hAi : airyAi z = airyComb z :=
    congrFun (eq_of_airy_ode differentiable_airyAi differentiable_airyComb airyAi_ode
      airyComb_ode (w := 0) airyComb_zero.symm deriv_airyComb_zero.symm) z
  have hint : Integrable (fun y : ℝ => I * kern z (-a + y * I)) := by
    have := (integrable_line hre).const_mul (I * cexp (-(2 / 3) * a ^ 3))
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [hz, kern_line]; ring
  have hsq : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hsq' : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have h3 : 0 < Real.sqrt 3 / 2 := by positivity
  have hlo : Tendsto (fun R : ℝ => -1 * R * Real.sqrt 3 / 2 + a.im) atTop atBot :=
    (tendsto_lin_neg (-(Real.sqrt 3 / 2)) a.im (by linarith)).congr fun R => by ring
  have hhi : Tendsto (fun R : ℝ => 1 * R * Real.sqrt 3 / 2 + a.im) atTop atTop :=
    (tendsto_lin (Real.sqrt 3 / 2) a.im h3).congr fun R => by ring
  have hM := intervalIntegral_tendsto_integral hint hlo hhi
  have hM' : ∀ R : ℝ, ∫ y in (-1 * R * Real.sqrt 3 / 2 + a.im)..(1 * R * Real.sqrt 3 / 2 + a.im),
      I * kern z (-a + y * I) =
      E (-a + ((1 * R * Real.sqrt 3 / 2 + a.im : ℝ) : ℂ) * I) -
      E (-a + ((-1 * R * Real.sqrt 3 / 2 + a.im : ℝ) : ℂ) * I) := by
    intro R
    rw [seg_integral hE (-a) I]
  have D1 := ray_to_line hE hsq hre
  have D2 := ray_to_line hE hsq' hre
  have hsum := (D1.add hM).sub D2
  rw [zero_add, sub_zero] at hsum
  have T1 := ray_tendsto hE (ν := rot 1) (rot_cube hsq)
  have T2 := ray_tendsto hE (ν := rot (-1)) (rot_cube hsq')
  have hT := T1.sub T2
  have hsum' : Tendsto (fun R : ℝ => (E (rot 1 * R) - E 0) - (E (rot (-1) * R) - E 0)) atTop
      (𝓝 (∫ y : ℝ, I * kern z (-a + y * I))) := by
    refine hsum.congr fun R => ?_
    rw [hM' R]; ring
  have uniq := tendsto_nhds_unique hT hsum'
  have hL : (∫ y : ℝ, I * kern z (-a + y * I)) =
      I * cexp (-(2 / 3) * a ^ 3) * ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3) := by
    have : ∀ y : ℝ, I * kern z (-a + y * I) = (I * cexp (-(2 / 3) * a ^ 3)) *
        cexp (-(a * (y : ℂ) ^ 2) + I * (y : ℂ) ^ 3 / 3) := by
      intro y; simp only [hz, kern_line]; ring
    simp_rw [this]; exact MeasureTheory.integral_const_mul _ _
  rw [hL] at uniq
  rw [hAi]
  unfold airyComb
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp
  field_simp at uniq
  linear_combination uniq

end AiryPort.R7
